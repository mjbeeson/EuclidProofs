import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crosssymmetric» (A B C D : 𝕄) (h1 : CR A B C D) :
    CR C D A B := by
  obtain ⟨Q, h2⟩ := id h1
  have h6 : CR C D A B := ⟨Q, (show BE C Q D by bk), (show BE A Q B by bk)⟩
  exact h6

end Euclid
