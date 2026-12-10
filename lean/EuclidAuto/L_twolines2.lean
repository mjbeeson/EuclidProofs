import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twolines2» (A B C D P Q : 𝕄) (h1 : NE A B) (h2 : NE C D) (h3 : CO P A B) (h4 : CO P C D) (h5 : CO Q A B) (h6 : CO Q C D) (h7 : ¬((CO A C D) ∧ (CO B C D))) :
    P = Q := by
  have h59 : P = Q := by
    have hf : (NE P Q) → False := by
      intro h10
      have h13 : CO C P Q := «lemma:collinear4» D C P Q (by bk) (by bk) (by bk)
      have h16 : CO B P Q := «lemma:collinear4» A B P Q (by bk) (by bk) h1
      have h20 : CO Q C B := «lemma:collinear4» P Q C B (by bk) (by bk) h10
      have h42 : NE Q C := by
        intro h22
        have h27 : CO A Q P := «lemma:collinear4» B A Q P (by bk) (by bk) (by bk)
        have h29 : CO C P B := by have hr := (show CO Q P B by bk); subst h22; exact hr
        have h30 : CO C P A := by have hr := (show CO Q P A by bk); subst h22; exact hr
        have h36 : NE P C := by
          intro h34
          have h35 : P = Q := by subst h22; exact h34
          exact h10 h35
        have h37 : CO C D A := «lemma:collinear4» P C D A (by bk) (by bk) h36
        have h38 : CO C D B := «lemma:collinear4» P C D B (by bk) (by bk) h36
        exact h7 (show (CO A C D) ∧ (CO B C D) by bk)
      have h43 : CO C B D := «lemma:collinear4» Q C B D h20 (by bk) h42
      have h47 : NE B A := by
        intro h45
        exact h1 (show A = B by bk)
      have h50 : CO A P Q := «lemma:collinear4» B A P Q (by bk) (by bk) h47
      have h54 : CO Q C A := «lemma:collinear4» P Q C A (by bk) (by bk) h10
      have h56 : CO C A D := «lemma:collinear4» Q C A D h54 (by bk) h42
      exact h7 (show (CO A C D) ∧ (CO B C D) by bk)
    exact Classical.byContradiction hf
  exact h59

end Euclid
