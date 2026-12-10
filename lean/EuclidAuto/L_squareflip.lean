import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareflip» (A B C D : 𝕄) (h1 : SQ A B C D) :
    SQ B A D C := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h13 : RR C B A := «lemma:8.2» A B C (by bk)
  have h14 : RR B A D := «lemma:8.2» D A B (by bk)
  have h15 : RR A D C := «lemma:8.2» C D A (by bk)
  have h16 : RR D C B := «lemma:8.2» B C D (by bk)
  have h18 : SQ B A D C := ⟨(show EE B A D C by bk), (show EE B A A D by bk), (show EE B A C B by bk), h13, h14, h15, h16⟩
  exact h18

end Euclid
