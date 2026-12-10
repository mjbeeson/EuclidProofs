import EuclidLean.Basic
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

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
  have h9 : NE B A := «lemma:inequalitysymmetric» A B h7
  have h10 : CO B A P := («lemma:collinearorder» A B P h2).1
  have h11 : CO B A Q := («lemma:collinearorder» A B Q h3).1
  have h12 : CO A P Q := «lemma:collinear4» B A P Q h10 h11 h9
  have h13 : CO P Q A := («lemma:collinearorder» A P Q h12).2.1
  have h14 : CO P Q B := («lemma:collinearorder» B P Q h8).2.1
  have h18 : NC P Q C := by
    have hf : (CO P Q C) → False := by
      intro h15
      have h16 : CO A B C := «lemma:collinear5» P Q A B C h4 h13 h14 h15
      have h17 : NC A B C := h1
      exact nc_co_false h17 h16
    exact nc_of_not_co hf
  exact h18

end Euclid
