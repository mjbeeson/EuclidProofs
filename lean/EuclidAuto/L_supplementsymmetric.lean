import EuclidAuto.Basic
import EuclidAuto.L_ray5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementsymmetric» (A B C E D : 𝕄) (h1 : SU A B C E D) :
    SU D B E C A := by
  have h2 : (RA B C E) ∧ (BE A B D) := h1
  have h6 : RA B E C := «lemma:ray5» B C E (by bk)
  have h7 : SU D B E C A := ⟨h6, (show BE D B A by bk)⟩
  exact h7

end Euclid
