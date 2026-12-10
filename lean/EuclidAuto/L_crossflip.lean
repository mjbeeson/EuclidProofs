import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossflip» (A B C D : 𝕄) (h1 : CR A B C D) :
    (CR B A C D) ∧ (CR A B D C) ∧ (CR B A D C) := by
  obtain ⟨Q, h2⟩ := id h1
  have h8 : CR B A C D := ⟨Q, (show BE B Q A by bk), (show BE C Q D by bk)⟩
  have h10 : CR A B D C := ⟨Q, (show BE A Q B by bk), (show BE D Q C by bk)⟩
  have h12 : CR B A D C := ⟨Q, (show BE B Q A by bk), (show BE D Q C by bk)⟩
  exact (show (CR B A C D) ∧ (CR A B D C) ∧ (CR B A D C) by bk)

end Euclid
