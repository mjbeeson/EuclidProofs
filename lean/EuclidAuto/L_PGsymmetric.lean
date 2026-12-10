import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGsymmetric» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG C D A B := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h9 : PG C D A B := ⟨(show PR C D A B by bk), (show PR C B D A by bk)⟩
  exact h9

end Euclid
