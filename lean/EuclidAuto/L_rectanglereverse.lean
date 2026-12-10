import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglereverse» (A B C D : 𝕄) (h1 : RE A B C D) :
    RE D C B A := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h8 : RR A D C := «lemma:8.2» C D A (by bk)
  have h9 : RR D C B := «lemma:8.2» B C D (by bk)
  have h10 : RR C B A := «lemma:8.2» A B C (by bk)
  have h11 : RR B A D := «lemma:8.2» D A B (by bk)
  obtain ⟨M, h12⟩ := (show CR A C B D by bk)
  have h17 : CR D B C A := ⟨M, (show BE D M B by bk), (show BE C M A by bk)⟩
  have h19 : RE D C B A := ⟨h8, h9, h10, h11, h17⟩
  exact h19

end Euclid
