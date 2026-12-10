import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthannotequal» (A B C D : 𝕄) (h1 : LT A B C D) :
    (NE A B) ∧ (NE C D) := by
  obtain ⟨E, h2⟩ := id h1
  have h6 : NE A B := «axiom:nocollapse» C E A B (by bk) (by bk)
  exact (show (NE A B) ∧ (NE C D) by bk)

end Euclid
