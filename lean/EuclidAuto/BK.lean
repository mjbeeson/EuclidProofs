import Lean
import EuclidAuto.Basic
import EuclidAuto.L_collinearorder
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_NCorder
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_equalanglessymmetric
import EuclidAuto.L_ABCequalsCBA
import EuclidAuto.L_equalanglesreflexive
import EuclidAuto.L_parallelflip
import EuclidAuto.L_samesidesymmetric
import EuclidAuto.L_parallelsymmetric
import EuclidAuto.L_equalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem bk_collinearorder_1 (A B C : 𝕄) (h1 : CO A B C) : CO B A C := («lemma:collinearorder» A B C h1).1
theorem bk_collinearorder_2 (A B C : 𝕄) (h1 : CO A B C) : CO B C A := («lemma:collinearorder» A B C h1).2.1
theorem bk_collinearorder_3 (A B C : 𝕄) (h1 : CO A B C) : CO C A B := («lemma:collinearorder» A B C h1).2.2.1
theorem bk_collinearorder_4 (A B C : 𝕄) (h1 : CO A B C) : CO A C B := («lemma:collinearorder» A B C h1).2.2.2.1
theorem bk_collinearorder_5 (A B C : 𝕄) (h1 : CO A B C) : CO C B A := («lemma:collinearorder» A B C h1).2.2.2.2
theorem bk_betweennotequal_1 (A B C : 𝕄) (h1 : BE A B C) : NE B C := («lemma:betweennotequal» A B C h1).1
theorem bk_betweennotequal_2 (A B C : 𝕄) (h1 : BE A B C) : NE A B := («lemma:betweennotequal» A B C h1).2.1
theorem bk_betweennotequal_3 (A B C : 𝕄) (h1 : BE A B C) : NE A C := («lemma:betweennotequal» A B C h1).2.2
theorem bk_NCorder_1 (A B C : 𝕄) (h1 : NC A B C) : NC B A C := («lemma:NCorder» A B C h1).1
theorem bk_NCorder_2 (A B C : 𝕄) (h1 : NC A B C) : NC B C A := («lemma:NCorder» A B C h1).2.1
theorem bk_NCorder_3 (A B C : 𝕄) (h1 : NC A B C) : NC C A B := («lemma:NCorder» A B C h1).2.2.1
theorem bk_NCorder_4 (A B C : 𝕄) (h1 : NC A B C) : NC A C B := («lemma:NCorder» A B C h1).2.2.2.1
theorem bk_NCorder_5 (A B C : 𝕄) (h1 : NC A B C) : NC C B A := («lemma:NCorder» A B C h1).2.2.2.2
theorem bk_NCdistinct_1 (A B C : 𝕄) (h1 : NC A B C) : NE A B := («lemma:NCdistinct» A B C h1).1
theorem bk_NCdistinct_2 (A B C : 𝕄) (h1 : NC A B C) : NE B C := («lemma:NCdistinct» A B C h1).2.1
theorem bk_NCdistinct_3 (A B C : 𝕄) (h1 : NC A B C) : NE A C := («lemma:NCdistinct» A B C h1).2.2.1
theorem bk_NCdistinct_4 (A B C : 𝕄) (h1 : NC A B C) : NE B A := («lemma:NCdistinct» A B C h1).2.2.2.1
theorem bk_NCdistinct_5 (A B C : 𝕄) (h1 : NC A B C) : NE C B := («lemma:NCdistinct» A B C h1).2.2.2.2.1
theorem bk_NCdistinct_6 (A B C : 𝕄) (h1 : NC A B C) : NE C A := («lemma:NCdistinct» A B C h1).2.2.2.2.2
theorem bk_congruenceflip_1 (A B C D : 𝕄) (h1 : EE A B C D) : EE B A D C := («lemma:congruenceflip» A B C D h1).1
theorem bk_congruenceflip_2 (A B C D : 𝕄) (h1 : EE A B C D) : EE B A C D := («lemma:congruenceflip» A B C D h1).2.1
theorem bk_congruenceflip_3 (A B C D : 𝕄) (h1 : EE A B C D) : EE A B D C := («lemma:congruenceflip» A B C D h1).2.2
theorem bk_parallelflip_1 (A B C D : 𝕄) (h1 : PR A B C D) : PR B A C D := («lemma:parallelflip» A B C D h1).1
theorem bk_parallelflip_2 (A B C D : 𝕄) (h1 : PR A B C D) : PR A B D C := («lemma:parallelflip» A B C D h1).2.1
theorem bk_parallelflip_3 (A B C D : 𝕄) (h1 : PR A B C D) : PR B A D C := («lemma:parallelflip» A B C D h1).2.2
theorem bk_samesidesymmetric_1 (P Q A B : 𝕄) (h1 : SS P Q A B) : SS Q P A B := («lemma:samesidesymmetric» P Q A B h1).1
theorem bk_samesidesymmetric_2 (P Q A B : 𝕄) (h1 : SS P Q A B) : SS P Q B A := («lemma:samesidesymmetric» P Q A B h1).2.1
theorem bk_samesidesymmetric_3 (P Q A B : 𝕄) (h1 : SS P Q A B) : SS Q P B A := («lemma:samesidesymmetric» P Q A B h1).2.2

open Lean Elab Tactic Meta in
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

/-- bookkeeping: symmetry, reordering and distinctness facts, conjuncts and disjuncts -/
macro "bk_search" : tactic => `(tactic| (split_hyps; split_goal <;> solve_by_elim (maxDepth := 6) (intro := false) (constructor := false) (exfalso := false) only [*, bk_collinearorder_1, bk_collinearorder_2, bk_collinearorder_3, bk_collinearorder_4, bk_collinearorder_5, bk_betweennotequal_1, bk_betweennotequal_2, bk_betweennotequal_3, bk_NCorder_1, bk_NCorder_2, bk_NCorder_3, bk_NCorder_4, bk_NCorder_5, «lemma:inequalitysymmetric», «cn:equalityreflexive», «axiom:betweennesssymmetry», bk_NCdistinct_1, bk_NCdistinct_2, bk_NCdistinct_3, bk_NCdistinct_4, bk_NCdistinct_5, bk_NCdistinct_6, «lemma:congruencesymmetric», bk_congruenceflip_1, bk_congruenceflip_2, bk_congruenceflip_3, «lemma:equalanglessymmetric», «cn:congruencereflexive», «lemma:ABCequalsCBA», «lemma:equalanglesreflexive», bk_parallelflip_1, bk_parallelflip_2, bk_parallelflip_3, bk_samesidesymmetric_1, bk_samesidesymmetric_2, bk_samesidesymmetric_3, «lemma:parallelsymmetric», «lemma:equalitysymmetric», Or.inl, Or.inr]))

open Lean Elab Tactic in
/-- bk_search with its own budget of 20000 heartbeats, so that a failure is quick -/
elab "bk" : tactic => do
  let tac ← `(tactic| bk_search)
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000 }) <|
    Core.withCurrHeartbeats (evalTactic tac)

end Euclid
