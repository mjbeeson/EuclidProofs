import EuclidAuto.Basic
import EuclidAuto.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:NCorder» (A B C : 𝕄) (h1 : NC A B C) :
    (NC B A C) ∧ (NC B C A) ∧ (NC C A B) ∧ (NC A C B) ∧ (NC C B A) := by
  have h4 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h2
      have h3 : CO A B C := («lemma:collinearorder» B A C h2).1
      exact nc_co_false h1 h3
    exact nc_of_not_co hf
  have h7 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h5
      have h6 : CO A B C := («lemma:collinearorder» B C A h5).2.2.1
      exact nc_co_false h1 h6
    exact nc_of_not_co hf
  have h10 : NC C A B := by
    have hf : (CO C A B) → False := by
      intro h8
      have h9 : CO A B C := («lemma:collinearorder» C A B h8).2.1
      exact nc_co_false h1 h9
    exact nc_of_not_co hf
  have h13 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h11
      have h12 : CO A B C := («lemma:collinearorder» A C B h11).2.2.2.1
      exact nc_co_false h1 h12
    exact nc_of_not_co hf
  have h16 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h14
      have h15 : CO A B C := («lemma:collinearorder» C B A h14).2.2.2.2
      exact nc_co_false h1 h15
    exact nc_of_not_co hf
  have h17 : (NC B A C) ∧ (NC B C A) ∧ (NC C A B) ∧ (NC A C B) ∧ (NC C B A) := ⟨h4, h7, h10, h13, h16⟩
  exact h17

end Euclid
