import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:05» (A B C : 𝕄) (h1 : IS A B C) :
    EA A B C A C B := by
  have h2 : (TR A B C) ∧ (EE A B A C) := h1
  have h3 : TR A B C := h2.1
  have h4 : EE A B A C := h2.2
  have h5 : EE A C A B := «lemma:congruencesymmetric» A B A C h4
  have h6 : NC A B C := h3
  have h9 : NC C A B := by
    have hf : (CO C A B) → False := by
      intro h7
      have h8 : CO A B C := («lemma:collinearorder» C A B h7).2.1
      exact nc_co_false h6 h8
    exact nc_of_not_co hf
  have h10 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h9
  have h11 : (EE C B B C) ∧ (EA A C B A B C) ∧ (EA A B C A C B) := «proposition:04» A C A B B C h5 h4 h10
  have h12 : EA A B C A C B := h11.2.2
  exact h12

end Euclid
