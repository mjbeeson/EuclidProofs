#!/usr/bin/env python3
"""Translate the .prf proofs of EuclidProofs into Lean 4.

Usage (from the repository root or anywhere):
    python3 lean/LeanExport.py            # translate every proof in $results
    python3 lean/LeanExport.py --auto     # the same, with bookkeeping steps left to a tactic
    python3 lean/LeanExport.py NAME ...   # only the named proofs (e.g. Prop01.prf lemma names)

The theorem statements, axioms and definitions are read from Axioms.php (via php).
Each proof is replayed exactly as CheckProofs.php replays it: the same unification,
the same search through the lines proved so far, the same rules for cases, reductio,
definitions and equality substitution.  Where the checker finds an instantiation,
this script records it and writes the corresponding explicit Lean term.

Output: lean/EuclidLean/Basic.lean (signature, definitions, axioms) and one file per proof.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
AUTO = '--auto' in sys.argv
OUTDIR = os.path.join(HERE, 'EuclidAuto' if AUTO else 'EuclidLean')
LIB = 'EuclidAuto' if AUTO else 'EuclidLean'

# ---------------------------------------------------------------- data from Axioms.php
PHP = ('include "Axioms.php"; $o=["axioms"=>[],"definitions"=>[],"results"=>[]];'
       'foreach($axioms as $a) $o["axioms"][]=(array)$a;'
       'foreach($definitions as $d) $o["definitions"][]=(array)$d;'
       'foreach($results as $r) $o["results"][]=(array)$r; echo json_encode($o);')
DATA = json.loads(subprocess.run(['php', '-r', PHP], cwd=REPO, capture_output=True,
                                 text=True, check=True).stdout)
ARITY = {a: int(b) for a, b in re.findall(r'"(\w\w)"\s*=>\s*(\d+)',
                                         open(os.path.join(REPO, 'Axioms.php')).read())}

def aslist(x):
    return [x] if isinstance(x, str) else list(x)

AXIOMS = {(a['kind'], a['label']): a for a in DATA['axioms']}
DEFS = {d['label']: d for d in DATA['definitions']}
RESULTS = {(r['kind'], r['label']): r for r in DATA['results']}
ORDER = [(r['kind'], r['label']) for r in DATA['results']]
# equality facts that are theorems of Lean's logic, not axioms of the model
LOGICAL_CN = {'equalitytransitive', 'equalityreflexive', 'stability'}

def implicit_vars(d):
    """letters of a definiens that are neither in the definiendum nor declared existential"""
    return [v for v in letters(d['conclusion']) if v not in args(d['hypotheses']) and v not in d['existential']]


# bookkeeping: symmetry, reordering, distinctness and reflexivity facts.  In --auto mode lines
# justified by these (and lines with no reason that only repeat, extract or assemble
# conjuncts or disjuncts) are not written; the tactic bk finds them where they are used.
BOOKKEEPING = ['collinearorder', 'betweennotequal', 'NCorder', 'inequalitysymmetric',
               'equalityreflexive', 'betweennesssymmetry', 'NCdistinct', 'congruencesymmetric',
               'congruenceflip', 'equalanglessymmetric', 'congruencereflexive', 'ABCequalsCBA',
               'equalanglesreflexive', 'parallelflip', 'samesidesymmetric', 'parallelsymmetric',
               'equalitysymmetric']

# ---------------------------------------------------------------- formulas (as in CheckProofs.php)
def functor(p): return p[:2]
def args(p): return p[2:]

def negation(x):
    f = functor(x)
    if f == 'NO': return args(x)
    if f == 'AN': return 'OR' + '|'.join(negation(z) for z in args(x).split('+'))
    if f == 'OR': return 'AN' + '+'.join(negation(z) for z in args(x).split('|'))
    g = {'EQ': 'NE', 'NE': 'EQ', 'CO': 'NC', 'NC': 'CO'}.get(f, 'NO' + f)
    return g + args(x)

def contradictory(p, q):
    if functor(p) == 'NO' and args(p) == q: return True
    if functor(q) == 'NO' and args(q) == p: return True
    if {functor(p), functor(q)} in ({'NE', 'EQ'}, {'NC', 'CO'}) and args(p) == args(q): return True
    return p == negation(q) or q == negation(p)

def exhaustive(a):
    if len(a) == 2 and contradictory(a[0], a[1]): return True
    n = len(a)
    if functor(a[-1]) == 'AN':
        t = args(a[-1]).split('+')
        return len(t) == n - 1 and all(negation(a[i]) == t[i] for i in range(n - 1))
    if functor(a[0]) == 'AN':
        t = args(a[0]).split('+')
        return len(t) == n - 1 and all(negation(a[i + 1]) == t[i] for i in range(n - 1))
    return False

def as_formula(q):
    q = aslist(q)
    return q[0] if len(q) == 1 else 'AN' + '+'.join(q)

def unify(p, q, init=None):
    """match pattern q against p; return dict (variables of q -> letters of p) or None"""
    q = as_formula(q) if not isinstance(q, str) else q
    if len(p) != len(q) or functor(p) != functor(q): return None
    f = functor(p)
    if f == 'NO': return unify(args(p), args(q), init)
    if f in ('AN', 'OR'):
        sep = '+' if f == 'AN' else '|'
        P, Q = args(p).split(sep), args(q).split(sep)
        if len(P) != len(Q): return None
        m = dict(init or {})
        for x, y in zip(P, Q):
            m = unify(x, y, m)
            if m is None: return None
        return m
    p, q = args(p), args(q)
    if len(p) != ARITY[f]: raise Exception('wrong arity ' + f)
    m = dict(init or {})
    for a, b in zip(p, q):
        if b in m and m[b] != a: return None
        m[b] = a
    return m

def apply(u, f):
    fn = functor(f)
    if fn == 'NO': return 'NO' + apply(u, args(f))
    if fn == 'AN': return 'AN' + '+'.join(apply(u, z) for z in args(f).split('+'))
    if fn == 'OR': return 'OR' + '|'.join(apply(u, z) for z in args(f).split('|'))
    return fn + ''.join(u.get(c, c) for c in args(f))

def implies(eq, r, p):
    if len(r) != len(p) or functor(r) != functor(p): return False
    X, Y = eq[2], eq[3]
    return all(a == b or {a, b} == {X, Y} for a, b in zip(args(r), args(p)))

def letters(s):
    """point letters of a formula or list of formulas, in order of first occurrence"""
    out = []
    for f in aslist(s):
        fn = functor(f)
        if fn == 'NO': sub = letters(args(f))
        elif fn == 'AN': sub = letters(args(f).split('+'))
        elif fn == 'OR': sub = letters(args(f).split('|'))
        else: sub = list(args(f))
        for c in sub:
            if c not in out: out.append(c)
    return out

# ---------------------------------------------------------------- Lean rendering
PRIMS = ['BE', 'EE', 'CI', 'ET', 'EF']

def lean(f, top=True):
    fn = functor(f)
    if fn == 'NO':
        s = '¬' + lean(args(f), False)
    elif fn == 'AN':
        s = ' ∧ '.join(lean(z, False) for z in args(f).split('+'))
        return s if top else '(' + s + ')'
    elif fn == 'OR':
        s = ' ∨ '.join(lean(z, False) for z in args(f).split('|'))
        return s if top else '(' + s + ')'
    elif fn == 'EQ':
        s = args(f)[0] + ' = ' + args(f)[1]
        return s if top else '(' + s + ')'
    else:
        s = fn + ' ' + ' '.join(args(f))
    return s if top else '(' + s + ')'

def ident(kind, label): return '«%s:%s»' % (kind, label)

def module(kind, label):
    s = re.sub(r'[^A-Za-z0-9]', '_', label)
    return ('Prop' if kind == 'proposition' else 'L_') + s

def proj(t, i, n):
    """i-th component (0-based) of an n-fold right-nested conjunction t"""
    if n == 1: return t
    t = paren(t)
    return t + '.2' * i + ('.1' if i < n - 1 else '')

def paren(t):
    if re.fullmatch(r'⟦a?\d+⟧', t): return t
    return t if re.fullmatch(r"[\w'✝.«»:-]+", t) else '(' + t + ')'

def inj_term(t, j, n):
    if n == 1: return t
    s = t if j == n - 1 else 'Or.inl ' + paren(t)
    for _ in range(j): s = 'Or.inr (' + s + ')'
    return s

class Fail(Exception): pass

def keep(t):
    """obtain would clear a hypothesis it destructs; the .prf proofs may use it again"""
    return 'id ' + t if re.fullmatch(r"h\d+'?", t) else t

def close(X, Y, f):
    """X and Y are complementary formulas; f : Y → False.  Return a term of type X."""
    if X == 'NO' + Y: return f
    if Y == 'NO' + X: return 'Classical.byContradiction ' + paren(f)
    fx, fy = functor(X), functor(Y)
    if args(X) == args(Y):
        if (fx, fy) == ('NE', 'EQ'): return f
        if (fx, fy) == ('EQ', 'NE'): return 'Classical.byContradiction ' + paren(f)
        if (fx, fy) == ('NC', 'CO'): return 'nc_of_not_co ' + paren(f)
        if (fx, fy) == ('CO', 'NC'): return 'co_of_not_nc ' + paren(f)
    if fx == 'AN' and fy == 'OR':
        xs, ys = args(X).split('+'), args(Y).split('|')
        if len(xs) == len(ys):
            n = len(xs)
            return '⟨' + ', '.join(close(xs[i], ys[i], 'fun h => %s (%s)' % (paren(f), inj_term('h', i, n)))
                                   for i in range(n)) + '⟩'
    if fx == 'OR' and fy == 'AN':
        xs, ys = args(X).split('|'), args(Y).split('+')
        if len(xs) == len(ys):
            n = len(xs)
            inner = '⟨' + ', '.join(close(ys[i], xs[i], 'fun h => hn (%s)' % inj_term('h', i, n))
                                    for i in range(n)) + '⟩'
            return 'Classical.byContradiction (fun hn => %s %s)' % (paren(f), inner)
    if X == negation(Y) and functor(Y) not in ('AN', 'OR', 'NO', 'EQ', 'NE', 'CO', 'NC'):
        return f   # X is NO Y
    raise Fail('cannot close %s from %s' % (X, Y))

def contra(hp, p, hr, r):
    """p and r contradictory, hp : p, hr : r.  Return a term of type False."""
    if functor(p) == 'NO' and args(p) == r: return '%s %s' % (paren(hp), paren(hr))
    if functor(r) == 'NO' and args(r) == p: return '%s %s' % (paren(hr), paren(hp))
    if args(p) == args(r):
        fp, fr = functor(p), functor(r)
        if (fp, fr) == ('NE', 'EQ'): return '%s %s' % (paren(hp), paren(hr))
        if (fp, fr) == ('EQ', 'NE'): return '%s %s' % (paren(hr), paren(hp))
        if (fp, fr) == ('NC', 'CO'): return 'nc_co_false %s %s' % (paren(hp), paren(hr))
        if (fp, fr) == ('CO', 'NC'): return 'nc_co_false %s %s' % (paren(hr), paren(hp))
    if functor(p) == 'OR' or functor(r) == 'OR':
        if functor(p) != 'OR': hp, p, hr, r = hr, r, hp, p
        ds = args(p).split('|'); n = len(ds)
        cs = args(r).split('+') if functor(r) == 'AN' else None
        if cs is None or len(cs) != n: raise Fail('contra %s %s' % (p, r))
        def chain(k, t):
            branch = 'fun h => ' + contra('h', ds[k], proj(hr, k, n), cs[k])
            if k == n - 1: return '(%s) %s' % (branch, paren(t))
            return 'Or.elim %s (%s) (%s)' % (paren(t), branch, 'fun h => ' + chain(k + 1, 'h'))
        return chain(0, hp)
    raise Fail('contra %s %s' % (p, r))

# ---------------------------------------------------------------- the proof replay
MARK = None
LITERAL = set()
SITES = {}       # module -> [(lean line, column, .prf line)] for each use of bk
FBFILE = os.path.join(HERE, 'auto_fallback.json')
FALLBACK = json.load(open(FBFILE)) if AUTO and os.path.exists(FBFILE) else {}

class Proof:
    def __init__(self, kind, label):
        self.kind, self.label = kind, label
        self.thm = RESULTS[(kind, label)]
        self.file = ('Prop' if kind == 'proposition' else '') + label + '.prf'
        self.stack = []          # entries (formula, lean term) or MARK
        self.frames = [[]]       # nested lists of output lines
        self.fresh = 0
        self.imports = set()
        self.silents = {}
        self.fallback = set(FALLBACK.get(module(kind, label), []))
        self.auto = AUTO and module(kind, label) not in LITERAL and '*' not in self.fallback

    def emit(self, s): self.frames[-1].append(s)

    def entries(self, reverse=False):
        idx = range(len(self.stack))
        if reverse: idx = reversed(idx)
        for i in idx:
            if self.stack[i] is not MARK: yield i, self.stack[i]

    def push(self, f, t): self.stack.append((f, t))

    def backtrack(self):
        prev = None
        while True:
            t = self.stack.pop()
            if t is MARK: return prev
            prev = t

    # ---- search / verify, returning (unifier, list of lean terms for the hypotheses)
    def search(self, n, tocheck, unifier):
        if n == len(tocheck): return unifier, []
        h = tocheck[n]
        if functor(h) == 'OR':
            ds = args(h).split('|')
            for j, d in enumerate(ds):
                r = self.search(0, [d], unifier)
                if r:
                    r2 = self.search(n + 1, tocheck, r[0])
                    if r2: return r2[0], [inj_term(r[1][0], j, len(ds))] + r2[1]
        for i, (q, t) in self.entries(reverse=True):
            if functor(q) != functor(h): continue
            u = unify(q, h, unifier)
            if u is None: continue
            r2 = self.search(n + 1, tocheck, u)
            if r2: return r2[0], [t] + r2[1]
        return None

    def verify(self, tocheck, unifier):
        if isinstance(tocheck, str) and functor(tocheck) == 'OR':
            ds = args(tocheck).split('|')
            for j, d in enumerate(ds):
                r = self.verify(d, unifier)
                if r: return r[0], [inj_term(r[1][0], j, len(ds))]
        return self.search(0, aslist(tocheck), unifier)

    def name(self, ln): return 'h%d' % ln

    def with_fresh(self, prop, step):
        """letters of prop not yet bound denote arbitrary points (e.g. EEFCFC by congruencereflexive)"""
        bound = set(letters([q for _, (q, _) in self.entries()])) | set(self.univ)
        frame = self.frames[-1]; start = len(frame)
        step()
        new = [v for v in letters(prop) if v not in bound]
        if new and start < len(frame) and isinstance(frame[start], str) and frame[start].startswith('obtain ⟨'):
            got = frame[start][len('obtain ⟨'):].split('⟩')[0].split(', ')
            new = [v for v in new if v not in got]
        if new:
            if not bound: raise Fail('no point to start from')
            some = sorted(bound)[0]
            for v in reversed(new):
                frame.insert(start, 'obtain ⟨%s⟩ : Nonempty 𝕄 := ⟨%s⟩' % (v, some))

    def newvar(self, v):
        self.fresh += 1
        return 'v%d_%s' % (self.fresh, v)

    # ---- applying a lemma / axiom
    def app(self, kind, label, auth, unifier, hypterms):
        univ = [v for v in letters(aslist(auth['hypotheses']) + aslist(auth['conclusion']))
                if v not in auth['existential']]
        filler = next(iter(unifier.values()))
        pts = [unifier.get(v, filler) for v in univ]
        if kind in ('lemma', 'proposition'): self.imports.add((kind, label))
        hypterms = [re.sub(r'^⟦(\d+)⟧$', r'⟦a\1⟧', t) for t in hypterms]
        return ' '.join([ident(kind, label)] + pts + [paren(t) for t in hypterms])

    def bind(self, h, prop, term, existential, unifier, i=0, n=1):
        """h : prop is component i of n of the (possibly existential) statement proved by term"""
        if existential:
            names = [unifier.get(v) or self.newvar(v) for v in existential]
            if n == 1:
                self.emit('obtain ⟨%s, %s⟩ := %s' % (', '.join(names), h, keep(term)))
            else:
                self.emit('obtain ⟨%s, %s⟩ := %s' % (', '.join(names), h + "'", keep(term)))
                self.emit('have %s : %s := %s' % (h, lean(prop), proj(h + "'", i, n)))
        else:
            self.emit('have %s : %s := %s' % (h, lean(prop), proj(term, i, n) if n > 1 else term))
        self.push(prop, h)

    def lookup(self, c):
        """a term for c if c or a conjunct c of an AN is among the lines proved"""
        for _, (q, t) in self.entries():
            if q == c: return t
            if functor(q) == 'AN':
                cs = args(q).split('+')
                if c in cs: return proj(t, cs.index(c), len(cs))
        return None

    def def_forward(self, h, prop, e, d, u, which):
        """e proves the definiendum of d; prop is the conjunction of the definiens conjuncts in which"""
        concl = aslist(d['conclusion']); n = len(concl)
        imp = implicit_vars(d)
        ex = d['existential'] + ''.join(imp)
        if not ex:
            if len(which) == n:
                self.emit('have %s : %s := %s' % (h, lean(prop), e))
            else:
                self.emit('have %s : %s := %s' % (h, lean(prop), proj(e, which[0], n)))
            self.push(prop, h); return
        if not imp:
            if len(which) == 1: self.bind(h, prop, e, ex, u, which[0], n)
            else: self.bind(h, prop, e, ex, u)
            return
        # implicit variables: the checker lets them be any letters, so conjuncts that mention
        # them must already be among the lines proved; the others come from the definition
        names = [self.newvar(v) if v in imp else u[v] for v in ex]
        self.emit('obtain ⟨%s, %s⟩ := %s' % (', '.join(names), h + "'", keep(e)))
        impl_letters = {u[v] for v in imp if v in u}
        parts = []
        for k in which:
            c = apply(u, concl[k])
            if set(letters(c)) & impl_letters:
                t = self.lookup(c)
                if t is None: raise Fail('implicit variable in %s' % c)
                parts.append(t)
            else:
                parts.append(proj(h + "'", k, n))
        term = parts[0] if len(parts) == 1 else '⟨' + ', '.join(parts) + '⟩'
        self.emit('have %s : %s := %s' % (h, lean(prop), term))
        self.push(prop, h)

    def silent(self, prop, ln):
        self.silents[ln] = prop
        self.push(prop, '⟦%d⟧' % ln)

    def justify(self, ln, prop, reason):
        h = self.name(ln)
        kind, label = [x.strip() for x in reason.split(':')]
        if self.auto and label in BOOKKEEPING and ln not in self.fallback:
            self.silent(prop, ln); return
        if kind == 'defn':
            auth = DEFS[label]
        elif kind in ('lemma', 'proposition'):
            auth = RESULTS[(kind, label)]
        else:
            auth = AXIOMS[(kind, label)]
        if label == 'equalitysub':
            for _, (q, hq) in self.entries():
                if functor(q) != 'EQ': continue
                for _, (r, hr) in self.entries():
                    if implies(q, r, prop):
                        if r == prop:
                            self.emit('have %s : %s := %s' % (h, lean(prop), hr))
                        else:
                            if hr.startswith('⟦'):   # a bookkeeping fact: state it before substituting
                                self.emit('have %s : %s := by have hr := %s; subst %s; exact hr' % (h, lean(prop), hr, hq))
                            else:
                                self.emit('have %s : %s := by subst %s; exact %s' % (h, lean(prop), hq, hr))
                        self.push(prop, h); return
            raise Fail('equalitysub ' + prop)
        concl = aslist(auth['conclusion'])
        ex = auth['existential']
        isdef = kind == 'defn'
        if functor(prop) not in ('AN', 'OR') and isinstance(auth['conclusion'], list):
            unifier = None
            for i, x in enumerate(concl):
                unifier = unify(prop, x)
                if unifier is None: continue
                r = self.verify(auth['hypotheses'], unifier)
                if r:
                    u, terms = r
                    if isdef:     # forward use of a definition: terms[0] proves the definiendum
                        self.def_forward(h, prop, terms[0], auth, u, [i])
                    else:
                        self.bind(h, prop, self.app(kind, label, auth, u, terms), ex, u, i, len(concl))
                    return
            if unifier is None and isdef:   # backward use of a definition
                u0 = unify(prop, auth['hypotheses'])
                if u0 is None: raise Fail('cannot unify %s with %s' % (prop, auth['hypotheses']))
                r = self.verify(concl, u0)
                if r:
                    u, terms = r
                    wit = [u[v] for v in ex + ''.join(implicit_vars(auth))]
                    term = terms[0] if len(terms) == 1 and not wit else '⟨' + ', '.join(wit + terms) + '⟩'
                    self.emit('have %s : %s := %s' % (h, lean(prop), term)); self.push(prop, h); return
                if len(concl) == 1 and functor(concl[0]) == 'OR':
                    ds = args(concl[0]).split('|')
                    for j, d in enumerate(ds):
                        r = self.verify(d, u0)
                        if r:
                            self.emit('have %s : %s := %s' % (h, lean(prop), inj_term(r[1][0], j, len(ds))))
                            self.push(prop, h); return
            raise Fail('failed to check %s by %s' % (prop, reason))
        u0 = unify(prop, auth['conclusion'])
        if u0 is None:
            raise Fail('cannot unify %s with conclusion of %s' % (prop, label))
        r = self.verify(auth['hypotheses'], u0)
        if not r: raise Fail('cannot verify hypotheses of %s for %s' % (label, prop))
        u, terms = r
        if isdef:
            self.def_forward(h, prop, terms[0], auth, u, list(range(len(concl))))
            return
        self.bind(h, prop, self.app(kind, label, auth, u, terms), ex, u)

    def no_reason(self, ln, prop):
        h = self.name(ln)
        if self.auto and ln not in self.fallback:
            start = len(self.frames[-1])
            self.auto = False
            try:
                self.no_reason(ln, prop)
            finally:
                self.auto = True
            emitted = self.frames[-1][start:]
            simple = len(emitted) == 1 and isinstance(emitted[0], str) and 'Or.elim' not in emitted[0] \
                and 'Classical' not in emitted[0] and 'fun h' not in emitted[0]
            if simple:
                del self.frames[-1][start:]
                self.stack.pop()
                self.silent(prop, ln)
            return
        if functor(prop) == 'AN':
            premise = 'NO' + negation(prop)
            for _, (q, t) in self.entries():
                if q == premise:
                    cs = args(prop).split('+')
                    ns = args(negation(prop)).split('|')
                    term = '⟨' + ', '.join(close(cs[i], ns[i], 'fun h => %s (%s)' % (t, inj_term('h', i, len(cs))))
                                           for i in range(len(cs))) + '⟩'
                    self.emit('have %s : %s := %s' % (h, lean(prop), term)); self.push(prop, h); return
            terms = []
            for s in args(prop).split('+'):
                t = next((t for _, (q, t) in self.entries() if q == s), None)
                if t is None: raise Fail('could not check %s in %s' % (s, prop))
                terms.append(t)
            self.emit('have %s : %s := ⟨%s⟩' % (h, lean(prop), ', '.join(terms))); self.push(prop, h); return
        for _, (q, t) in self.entries():
            if q == prop:
                self.emit('have %s : %s := %s' % (h, lean(prop), t)); self.push(prop, h); return
            if functor(q) == 'AN':
                cs = args(q).split('+')
                if prop in cs:
                    self.emit('have %s : %s := %s' % (h, lean(prop), proj(t, cs.index(prop), len(cs))))
                    self.push(prop, h); return
        if functor(prop) == 'OR':
            ds = args(prop).split('|')
            for j, x in enumerate(ds):
                for _, (q, t) in self.entries():
                    if q == x:
                        self.emit('have %s : %s := %s' % (h, lean(prop), inj_term(t, j, len(ds))))
                        self.push(prop, h); return
            prev = self.stack[-1]
            if prev is not MARK and functor(prev[0]) == 'OR':
                R = args(prev[0]).split('|')
                if all(x in R for x in ds):
                    def branch(x):
                        if x in ds: return inj_term('h', ds.index(x), len(ds))
                        nt = next(t for _, (q, t) in self.entries() if q == negation(x))
                        return 'False.elim (%s)' % contra('h', x, nt, negation(x))
                    def chain(k, t):
                        b = 'fun h => ' + branch(R[k])
                        if k == len(R) - 1: return '(%s) %s' % (b, paren(t))
                        return 'Or.elim %s (%s) (fun h => %s)' % (paren(t), b, chain(k + 1, 'h'))
                    self.emit('have %s : %s := %s' % (h, lean(prop), chain(0, prev[1])))
                    self.push(prop, h); return
        raise Fail('could not check %s' % prop)

    def exhaustive_term(self, cases):
        n = len(cases)
        if n == 2 and contradictory(cases[0], cases[1]):
            return 'Classical.byCases (fun h : %s => Or.inl h) (fun h => Or.inr %s)' % (
                lean(cases[0]), paren(close(cases[1], cases[0], 'h')))
        if functor(cases[-1]) == 'AN':
            negs = args(cases[-1]).split('+')
            def build(k):
                if k == n - 1:
                    return inj_term('⟨' + ', '.join(close(negs[i], cases[i], 'n%d' % i) for i in range(n - 1)) + '⟩',
                                    n - 1, n)
                return 'Classical.byCases (fun h : %s => %s) (fun n%d => %s)' % (
                    lean(cases[k]), inj_term('h', k, n), k, build(k + 1))
            return build(0)
        negs = args(cases[0]).split('+')
        def build(k):
            if k == n:
                return inj_term('⟨' + ', '.join(close(negs[i - 1], cases[i], 'n%d' % i) for i in range(1, n)) + '⟩',
                                0, n)
            return 'Classical.byCases (fun h : %s => %s) (fun n%d => %s)' % (
                lean(cases[k]), inj_term('h', k, n), k, build(k + 1))
        return build(1)

    def run(self):
        self.univ = self.statement()[0]
        lines = open(os.path.join(REPO, self.file)).read().split('\n')
        last = [l for l in lines if l.strip()][-1].strip().split()[0]
        hyps, hypflag = [], True
        groups = []   # open cases groups: dict(goal, cases, src, blocks)
        for ln0, raw in enumerate(lines):
            ln = ln0 + 1
            line = re.sub(r'(%|//).*$', '', raw.strip()).strip()
            if not line: continue
            if hypflag:
                if ' ' not in line:
                    hyps.append((line, self.name(ln))); self.push(line, self.name(ln)); continue
                hypflag = False
                if hyps != [] and [x for x, _ in hyps] != aslist(self.thm['hypotheses']):
                    raise Fail('hypotheses do not match')
            if line.startswith('cases'):
                goal, cs = line.split(':', 1)
                goal = re.match(r'cases\s*(.*)', goal).group(1).strip()
                cases = [c.strip() for c in cs.split('|')]
                orf = 'OR' + cs.strip()
                src = next((t for _, (q, t) in self.entries() if q == orf), None)
                if src is None:
                    if not exhaustive(cases): raise Fail('cases not exhaustive')
                    src = self.exhaustive_term(cases)
                groups.append({'goal': goal, 'cases': cases, 'src': src, 'blocks': {}, 'orf': orf})
                continue
            if re.match(r'^case ', line):
                x = line.split(':', 1)[1].strip()
                self.stack.append(MARK); self.push(x, self.name(ln))
                self.frames.append([]); groups[-1]['current'] = (x, self.name(ln))
                continue
            if 'qedcase' in line:
                g = groups[-1]
                top = self.stack[-1]
                if top[0] != g['goal']: raise Fail("case doesn't end with goal")
                self.emit('exact ' + top[1])
                body = self.frames.pop()
                x, hn = g['current']
                g['blocks'][x] = (hn, body)
                self.backtrack()
                continue
            if ' ' in line:
                m = re.match(r'(\S*)\s*(\S*)', line)
                prop, reason = m.group(1), m.group(2).strip()
                h = self.name(ln)
                if reason == 'reductio':
                    p, hp = self.stack[-1]
                    rr = next(((r, hr) for _, (r, hr) in self.entries() if contradictory(p, r)), None)
                    if rr is None: raise Fail('reductio: no contradiction')
                    false_term = contra(hp, p, rr[1], rr[0])
                    body = self.frames.pop()
                    A, ha = self.backtrack()
                    ok = (negation(prop) == A or negation(A) == prop or prop == 'NO' + A or A == 'NO' + prop)
                    if not ok: raise Fail('reductio: not the negation of the assumption')
                    cl = close(prop, A, 'hf')
                    self.emit('have %s : %s := by' % (h, lean(prop)))
                    if cl == 'hf':
                        self.emit(['intro %s' % ha] + body + ['exact ' + false_term])
                    else:
                        self.emit(['have hf : %s → False := by' % lean(A, False),
                                   ['intro %s' % ha] + body + ['exact ' + false_term],
                                   'exact ' + cl])
                    self.push(prop, h)
                    continue
                if reason == 'cases':
                    g = groups.pop()
                    if prop != g['goal']: raise Fail('cases goal mismatch')
                    names, bodies = [], []
                    for c in g['cases']:
                        if c not in g['blocks']: raise Fail('missing case ' + c)
                        names.append(g['blocks'][c][0]); bodies.append(g['blocks'][c][1])
                    # letters of the goal that are not yet bound are constructed inside each case
                    bound = set(letters([q for _, (q, _) in self.entries()])) | set(self.univ)
                    free = [v for v in letters(prop) if v not in bound]
                    if free:
                        self.emit('obtain ⟨%s, %s⟩ : ∃ %s, %s := by' % (', '.join(free), h, ' '.join(free), lean(prop)))
                        for nm, b in zip(names, bodies):
                            b[-1] = b[-1].replace('exact ', 'exact ⟨%s, ' % ', '.join(free), 1) + '⟩'
                    else:
                        self.emit('have %s : %s := by' % (h, lean(prop)))
                    inner = []
                    if g['src'].startswith('Classical'):
                        inner.append('have hor : %s := %s' % (lean(g['orf']), g['src']))
                        src = 'hor'
                    else:
                        src = g['src']
                    inner.append('rcases %s with %s' % (src, ' | '.join(names)))
                    for b in bodies:
                        inner.append(('·', b))
                    self.emit(inner)
                    self.push(prop, h)
                    continue
                if reason == 'assumption':
                    self.stack.append(MARK); self.push(prop, h); self.frames.append([])
                    continue
                self.with_fresh(prop, lambda: self.justify(ln, prop, reason))
            else:
                self.with_fresh(line, lambda: self.no_reason(ln, line))
        # conclusion
        con = as_formula(self.thm['conclusion'])
        u = unify(last, con, {})
        if u is None: raise Fail('conclusion does not match')
        lastterm = self.stack[-1][1]
        ex = self.thm['existential']
        final = '⟨%s, %s⟩' % (', '.join(u[v] for v in ex), lastterm) if ex else lastterm
        self.emit('exact ' + final)
        return hyps

    def statement(self):
        hyp = aslist(self.thm['hypotheses'])
        con = aslist(self.thm['conclusion'])
        ex = self.thm['existential']
        univ = [v for v in letters(hyp + con) if v not in ex]
        return univ, hyp, con, ex

def render(items, indent):
    out = []
    for it in items:
        if isinstance(it, str):
            out.append('  ' * indent + it)
        elif isinstance(it, tuple):     # bullet
            sub = render(it[1], indent + 1)
            sub[0] = '  ' * indent + '· ' + sub[0].lstrip()
            out += sub
        else:
            out += render(it, indent + 1)
    return out

def statement_text(name, univ, hypnames, hyp, con, ex):
    binders = ''
    if univ: binders += ' (%s : 𝕄)' % ' '.join(univ)
    for hn, f in zip(hypnames, hyp):
        binders += ' (%s : %s)' % (hn, lean(f))
    c = lean(as_formula(con))
    if ex: c = '∃ %s, %s' % (' '.join(ex), c)
    return 'theorem %s%s :\n    %s' % (name, binders, c)

HEADER = 'import %s.Basic\n%s\nset_option linter.unusedSectionVars false\nnamespace Euclid\nvariable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]\n\n'

def translate(kind, label):
    P = Proof(kind, label)
    hyps = P.run()
    univ, hyp, con, ex = P.statement()
    text = statement_text(ident(kind, label), univ, [n for _, n in hyps], hyp, con, ex) + ' := by\n'
    text += '\n'.join(render(P.frames[0], 1)) + '\n'
    imports = ''.join('import %s.%s\n' % (LIB, module(k, l)) for k, l in sorted(P.imports))
    if P.auto: imports += 'import %s.BK\nset_option maxHeartbeats 0\n' % LIB
    full = (HEADER % (LIB, imports) + text + '\nend Euclid\n').split('\n')
    for i, line in enumerate(full):
        while True:
            m = re.search(r'⟦(a?)(\d+)⟧', line)
            if not m: break
            ln = int(m.group(2))
            r = '(by bk)' if m.group(1) else '(show %s by bk)' % lean(P.silents[ln])
            SITES.setdefault(module(kind, label), []).append((i + 1, m.start(), ln))
            line = line[:m.start()] + r + line[m.end():]
        full[i] = line
    return '\n'.join(full)

# ---------------------------------------------------------------- Basic.lean
def basic():
    out = ['/-  Signature, definitions and axioms of the formal Euclid, generated from Axioms.php',
           '    by LeanExport.py.  One sort 𝕄: points, and circles too (a circle is an object J',
           '    with CI J C A B, "J is the circle with center C and radius AB").  -/',
           '',
           'set_option linter.unusedSectionVars false', '', 'class EuclidSig (𝕄 : Type) where']
    for p in PRIMS:
        out.append('  %s : %sProp' % (p, '𝕄 → ' * ARITY[p]))
    out += ['', 'export EuclidSig (%s)' % ' '.join(PRIMS), '', 'namespace Euclid', '',
            'variable {𝕄 : Type} [EuclidSig 𝕄]', '']
    # definitions in dependency order
    pending = list(DATA['definitions']); done = set(PRIMS) | {'EQ'}
    while pending:
        for d in pending:
            used = {functor(x) for x in atoms(d['conclusion'])}
            if used <= done:
                break
        else:
            raise Exception('cyclic definitions')
        pending.remove(d)
        D = d['hypotheses']; ex = d['existential'] + ''.join(implicit_vars(d))
        body = lean(as_formula(d['conclusion']))
        if ex: body = '∃ %s, %s' % (' '.join(ex), body)
        out.append('/-- %s -/' % d['english'])
        out.append('abbrev %s (%s : 𝕄) : Prop := %s' % (functor(D), ' '.join(args(D)), body))
        done.add(functor(D))
    out += ['', 'end Euclid', '', 'open Euclid in', 'class Euclid (𝕄 : Type) [EuclidSig 𝕄] : Prop where']
    for a in DATA['axioms']:
        if a['label'] in LOGICAL_CN or a['label'] == 'equalitysub': continue
        out.append('  %s : %s' % (ident(a['kind'], a['label']), axiom_type(a)))
    out += ['', 'namespace Euclid', '', 'variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]', '',
            '-- Facts about equality, which in Lean are part of the logic',
            'theorem «cn:equalitytransitive» (A C B : 𝕄) (h1 : A = C) (h2 : B = C) : A = B := h1.trans h2.symm',
            'theorem «cn:equalityreflexive» (A : 𝕄) : A = A := rfl',
            'theorem «cn:stability» (A B : 𝕄) (h : ¬NE A B) : A = B := Classical.byContradiction h',
            '',
            '-- Collinear and noncollinear are complementary',
            'theorem nc_of_not_co {A B C : 𝕄} (h : CO A B C → False) : NC A B C :=',
            '  ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e))),',
            '   fun b => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b))))),',
            '   fun b => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b))))),',
            '   fun b => h (Or.inr (Or.inr (Or.inr (Or.inl b))))⟩',
            'theorem co_of_not_nc {A B C : 𝕄} (h : NC A B C → False) : CO A B C :=',
            '  Classical.byContradiction fun hc => h (nc_of_not_co hc)',
            'theorem nc_co_false {A B C : 𝕄} (hn : NC A B C) (hc : CO A B C) : False := by',
            '  rcases hc with e | e | e | b | b | b',
            '  · exact hn.1 e',
            '  · exact hn.2.1 e',
            '  · exact hn.2.2.1 e',
            '  · exact hn.2.2.2.2.2 b',
            '  · exact hn.2.2.2.1 b',
            '  · exact hn.2.2.2.2.1 b',
            '', 'end Euclid', '']
    return '\n'.join(out)

def atoms(fs):
    for f in aslist(fs):
        fn = functor(f)
        if fn == 'NO': yield from atoms(args(f))
        elif fn == 'AN': yield from atoms(args(f).split('+'))
        elif fn == 'OR': yield from atoms(args(f).split('|'))
        else: yield f

def axiom_type(a):
    hyp, con, ex = aslist(a['hypotheses']), aslist(a['conclusion']), a['existential']
    univ = [v for v in letters(hyp + con) if v not in ex]
    c = lean(as_formula(con))
    if ex: c = '∃ %s, %s' % (' '.join(ex), c)
    parts = [lean(h, False) for h in hyp] + [c]
    s = ' → '.join(parts)
    return ('∀ (%s : 𝕄), ' % ' '.join(univ) + s) if univ else s

def literal_closure():
    """modules the bookkeeping lemmas depend on; in --auto mode these stay literal"""
    if not AUTO: return set()
    deps = {}
    for k, l in ORDER:
        P = Proof(k, l); P.auto = False
        P.run()
        deps[module(k, l)] = [module(a, b) for a, b in P.imports]
    out, todo = set(), ['L_' + b for b in BOOKKEEPING if ('lemma', b) in RESULTS]
    while todo:
        x = todo.pop()
        if x not in out:
            out.add(x); todo += deps[x]
    return out

def bk_module():
    """the tactic bk: backward search with the bookkeeping lemmas, one rule per conjunct"""
    rules, defs = [], []
    for b in BOOKKEEPING:
        if ('lemma', b) in RESULTS: k, auth = 'lemma', RESULTS[('lemma', b)]
        else:
            k = next(kk for kk in ('axiom', 'cn') if (kk, b) in AXIOMS); auth = AXIOMS[(k, b)]
        hyp, con = aslist(auth['hypotheses']), aslist(auth['conclusion'])
        univ = [v for v in letters(hyp + con) if v not in auth['existential']]
        if len(con) == 1:
            rules.append(ident(k, b)); continue
        for i, c in enumerate(con):
            nm = 'bk_%s_%d' % (b, i + 1)
            binders = (' (%s : 𝕄)' % ' '.join(univ)) + ''.join(' (h%d : %s)' % (n + 1, lean(x)) for n, x in enumerate(hyp))
            call = ' '.join([ident(k, b)] + univ + ['h%d' % (n + 1) for n in range(len(hyp))])
            defs.append('theorem %s%s : %s := %s' % (nm, binders, lean(c), proj(call, i, len(con))))
            rules.append(nm)
    imports = ''.join('import %s.L_%s\n' % (LIB, b) for b in BOOKKEEPING if ('lemma', b) in RESULTS)
    meta = '''open Lean Elab Tactic Meta in
/-- split every hypothesis that is written as a conjunction -/
partial def splitAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      match gs.toList with
      | [s] => return ← splitAnds s.mvarId
      | _ => return g
  return g

open Lean Elab Tactic in
elab "split_hyps" : tactic => do
  let g ← getMainGoal
  replaceMainGoal [← splitAnds g]

open Lean Elab Tactic Meta in
/-- split a goal that is written as a conjunction -/
partial def splitGoal (g : MVarId) : MetaM (List MVarId) := do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM splitGoal).flatten
  return [g]

open Lean Elab Tactic in
elab "split_goal" : tactic => do
  replaceMainGoal (← splitGoal (← getMainGoal))

'''
    return ('import Lean\nimport %s.Basic\n%s\nset_option linter.unusedSectionVars false\nnamespace Euclid\n'
            'variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]\n\n' % (LIB, imports) +
            '\n'.join(defs) + '\n\n' + meta +
            '/-- bookkeeping: symmetry, reordering and distinctness facts, conjuncts and disjuncts -/\n'
            'macro "bk_search" : tactic => `(tactic| (split_hyps; split_goal <;> solve_by_elim (maxDepth := 6) (intro := false) (constructor := false) (exfalso := false) only [*, %s, Or.inl, Or.inr]))\n\n'
            'open Lean Elab Tactic in\n'
            '/-- bk_search with its own budget of 20000 heartbeats, so that a failure is quick -/\n'
            'elab "bk" : tactic => do\n'
            '  let tac ← `(tactic| bk_search)\n'
            '  withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <|\n'
            '    Core.withCurrHeartbeats (evalTactic tac)\n'
            % ', '.join(rules) + '\nend Euclid\n')

def main():
    global LITERAL
    LITERAL = literal_closure()
    names = [a for a in sys.argv[1:] if not a.startswith('--')]
    os.makedirs(OUTDIR, exist_ok=True)
    open(os.path.join(OUTDIR, 'Basic.lean'), 'w').write(basic())
    if AUTO: open(os.path.join(OUTDIR, 'BK.lean'), 'w').write(bk_module())
    todo = ORDER
    if names:
        want = set(n.replace('.prf', '') for n in names)
        todo = [(k, l) for k, l in ORDER if l in want or ('Prop' + l) in want]
    mods = {}
    for k, l in ORDER:
        m = module(k, l)
        if m in mods: raise Exception('module name clash %s %s' % (m, mods[m]))
        mods[m] = l
    failures = []
    for k, l in todo:
        try:
            text = translate(k, l)
        except Fail as e:
            failures.append((k, l, str(e))); continue
        open(os.path.join(OUTDIR, module(k, l) + '.lean'), 'w').write(text)
    if not names:
        open(os.path.join(HERE, LIB + '.lean'), 'w').write(
            'import %s.Basic\n' % LIB + ''.join('import %s.%s\n' % (LIB, module(k, l)) for k, l in ORDER))
    if AUTO: json.dump(SITES, open(os.path.join(HERE, '.auto_sites.json'), 'w'))
    for f in failures: print('FAILED', *f)
    print('translated %d of %d' % (len(todo) - len(failures), len(todo)))

if __name__ == '__main__':
    main()
