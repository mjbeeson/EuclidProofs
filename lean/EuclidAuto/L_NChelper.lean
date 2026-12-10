import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:NChelper» (A B C P Q : 𝕄) (h1 : NC A B C) (h2 : CO A B P) (h3 : CO A B Q) (h4 : NE P Q) :
    NC P Q C := by
  have h7 : NE A B := by
    intro h5
    have h6 : CO A B C := Or.inl h5
    exact nc_co_false h1 h6
  have h8 : CO B P Q := «lemma:collinear4» A B P Q h2 h3 h7
  have h12 : CO A P Q := «lemma:collinear4» B A P Q (by bk) (by bk) (by bk)
  have h18 : NC P Q C := by
    have hf : (CO P Q C) → False := by
      intro h15
      have h16 : CO A B C := «lemma:collinear5» P Q A B C h4 (by bk) (by bk) h15
      exact nc_co_false (show NC A B C by bk) h16
    exact nc_of_not_co hf
  exact h18

end Euclid
