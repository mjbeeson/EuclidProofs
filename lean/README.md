# The proofs in Lean 4

`LeanExport.py` translates every proof checked by `CheckProofs.php` (the 409 proofs in `$results`
in `Axioms.php`) into Lean 4.  No Mathlib is needed; only core Lean.

## Building

    cd lean
    python3 LeanExport.py          # writes EuclidLean/*.lean (the literal translation)
    lake build EuclidLean          # checks all of them
    python3 LeanExport.py --auto   # writes EuclidAuto/*.lean (the automated version)
    lake build EuclidAuto

The Lean version is fixed in `lean-toolchain`.

## How the model is set up

`EuclidLean/Basic.lean` is generated from `Axioms.php`.  As in the NF work, a model is a type
with a class instance:

* `class EuclidSig (𝕄 : Type)` gives the primitive relations `BE` (betweenness), `EE`
  (congruence of segments), `CI` (J is the circle with center C and radius AB), `ET` and `EF`
  (equal triangles, equal quadrilaterals).  There is one sort: points and circles are both
  elements of 𝕄, just as the letters in a `.prf` file are untyped.
* Every definition in `Axioms.php` becomes an `abbrev`, with the same two-letter name.
  Equality is Lean's `=`, and `NE A B` is `¬ A = B`.
* `class Euclid (𝕄 : Type) [EuclidSig 𝕄] : Prop` has one field for each axiom, postulate and
  common notion, named as in the proofs: `«axiom:betweennesssymmetry»`, `«postulate:Euclid5»`,
  `«cn:congruencetransitive»`.  The common notions about equality are theorems of Lean's logic
  instead of axioms.

Each proof becomes a theorem with the same name as its reason in the `.prf` files, for example
`Euclid.«lemma:collinearorder»` and `Euclid.«proposition:IV.16A»`, in the file named like the
`.prf` file (`PropIV_16A.lean`, `L_collinearorder.lean`).

## The literal translation (EuclidLean)

The script replays each proof exactly as `CheckProofs.php` does: the same unification, the same
search through the lines proved so far, the same rules for cases, reductio, definitions and
`cn:equalitysub`.  Where the checker finds an instantiation, the script writes it down, so every
line of a `.prf` file becomes one Lean step with explicit points and hypotheses:

    have h5 : BE D C B := «axiom:innertransitivity» D C A B h4 h3

Hypotheses are named `hN` after the line number N in the `.prf` file.

## The automated version (EuclidAuto)

The same translation, except that lines justified by the bookkeeping lemmas (symmetry,
reordering, distinctness and reflexivity: `collinearorder`, `NCorder`, `betweennotequal`,
`inequalitysymmetric`, ...) and lines with no reason that only repeat, extract or assemble
conjuncts are not written.  Where a later step needs such a fact, the tactic `bk` (defined in
`EuclidAuto/BK.lean`) finds it by a depth-limited search with those lemmas.  Where `bk` fails or
is too slow, the line is written out as in the literal version; those places are listed in
`auto_fallback.json`.  The proofs of the bookkeeping lemmas themselves, and of the lemmas they
depend on, stay literal.

## Sizes and de Bruijn factors

Measured on 2026-12-10, against Heath's translation of the propositions formalized (statements
and proofs, without commentary; 25.1 KB after gzip):

| Version | Lines | gzip | de Bruijn factor |
|---|---|---|---|
| `.prf` files | 37,842 | 176 KB | 7.0 |
| Lean, literal (`EuclidLean`) | 46,736 | 474 KB | 18.9 |
| Lean, automated (`EuclidAuto`) | 29,532 | 300 KB | 11.9 |

In the automated version `bk` is used 16,958 times; at 43 places in 8 files it failed and the
line is written out instead.

## Two things the translation brought to light

* The definition `segmentcutscircle` (`CA`) mentioned C, P, Q (the center and radius of J)
  without declaring them existential, so the checker let a proof choose them freely in either
  direction.  They are now declared existential in `Axioms.php` (2026-12-10), and the two
  proofs that unfolded the definition with letters already in use (III.16C, III.17) now use
  fresh letters u, v, w.
* A line such as `EEFCFC cn:congruencereflexive` may mention a letter (here C) that occurs
  nowhere before: an arbitrary point.  In Lean such a point is introduced first with
  `obtain ⟨C⟩ : Nonempty 𝕄 := ⟨F⟩`.  This happens once, in `radiusunique`.
