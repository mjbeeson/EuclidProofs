import EuclidAuto.Basic
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:05» (A B C : 𝕄) (h1 : IS A B C) :
    EA A B C A C B := by
  have h2 : (TR A B C) ∧ (EE A B A C) := h1
  have h6 : NC A B C := (show TR A B C by bk)
  have h9 : NC C A B := by
    have hf : (CO C A B) → False := by
      intro h7
      exact nc_co_false h6 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h11 : (EE C B B C) ∧ (EA A C B A B C) ∧ (EA A B C A C B) := «proposition:04» A C A B B C (by bk) (by bk) (by bk)
  exact (show EA A B C A C B by bk)

end Euclid
