import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGflip» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG B A D C := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h8 : PG B A D C := ⟨(show PR B A D C by bk), (show PR B C A D by bk)⟩
  exact h8

end Euclid
