import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_trichotomy1
import EuclidAuto.Prop06a
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:06» (A B C : 𝕄) (h1 : TR A B C) (h2 : EA A B C A C B) :
    EE A B A C := by
  have h3 : ¬(LT A C A B) := «proposition:06a» A B C h1 h2
  have h4 : NC A B C := h1
  have h7 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h5
      exact nc_co_false h4 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h8 : TR A C B := h7
  have h10 : ¬(LT A B A C) := «proposition:06a» A C B h8 (by bk)
  have h11 : NE A B := («lemma:angledistinct» A B C A C B h2).1
  have h12 : NE A C := («lemma:angledistinct» A C B A B C (by bk)).1
  have h13 : EE A B A C := «lemma:trichotomy1» A B A C h10 h3 h11 h12
  exact h13

end Euclid
