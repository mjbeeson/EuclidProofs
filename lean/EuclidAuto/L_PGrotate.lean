import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGrotate» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG B C D A := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h9 : PG B C D A := ⟨(show PR B C D A by bk), (show PR B A C D by bk)⟩
  exact h9

end Euclid
