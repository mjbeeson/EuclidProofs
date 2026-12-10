import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglerotate» (A B C D : 𝕄) (h1 : RE A B C D) :
    RE B C D A := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  obtain ⟨M, h8⟩ := (show CR A C B D by bk)
  have h12 : CR B D C A := ⟨M, (show BE B M D by bk), (show BE C M A by bk)⟩
  have h13 : RE B C D A := ⟨(show RR A B C by bk), (show RR B C D by bk), (show RR C D A by bk), (show RR D A B by bk), h12⟩
  exact h13

end Euclid
