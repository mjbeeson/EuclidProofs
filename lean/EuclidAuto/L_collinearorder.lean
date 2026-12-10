import EuclidAuto.Basic
import EuclidAuto.L_collinear1
import EuclidAuto.L_collinear2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearorder» (A B C : 𝕄) (h1 : CO A B C) :
    (CO B A C) ∧ (CO B C A) ∧ (CO C A B) ∧ (CO A C B) ∧ (CO C B A) := by
  have h2 : CO B C A := «lemma:collinear2» A B C h1
  have h3 : CO C A B := «lemma:collinear2» B C A h2
  have h4 : CO B A C := «lemma:collinear1» A B C h1
  have h5 : CO A C B := «lemma:collinear2» B A C h4
  have h6 : CO C B A := «lemma:collinear2» A C B h5
  have h7 : (CO B A C) ∧ (CO B C A) ∧ (CO C A B) ∧ (CO A C B) ∧ (CO C B A) := ⟨h4, h2, h3, h5, h6⟩
  exact h7

end Euclid
