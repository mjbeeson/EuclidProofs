import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_collinearright
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementofright» (A B C D F : 𝕄) (h1 : SU A B C D F) (h2 : RR A B C) :
    (RR F B D) ∧ (RR D B F) := by
  have h3 : (RA B C D) ∧ (BE A B F) := h1
  have h6 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B F by bk)))))
  have h9 : RR F B C := «lemma:collinearright» A B C F h2 h6 (by bk)
  have h10 : RR F B D := «lemma:8.3» F B C D h9 (by bk)
  have h11 : RR D B F := «lemma:8.2» F B D h10
  exact (show (RR F B D) ∧ (RR D B F) by bk)

end Euclid
