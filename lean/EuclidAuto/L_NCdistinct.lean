import EuclidAuto.Basic
import EuclidAuto.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:NCdistinct» (A B C : 𝕄) (h1 : NC A B C) :
    (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE B A) ∧ (NE C B) ∧ (NE C A) := by
  have h4 : NE A B := by
    intro h2
    have h3 : CO A B C := Or.inl h2
    exact nc_co_false h1 h3
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h4
  have h8 : NE A C := by
    intro h6
    have h7 : CO A B C := Or.inr (Or.inl h6)
    exact nc_co_false h1 h7
  have h9 : NE C A := «lemma:inequalitysymmetric» A C h8
  have h12 : NE B C := by
    intro h10
    have h11 : CO A B C := Or.inr (Or.inr (Or.inl h10))
    exact nc_co_false h1 h11
  have h13 : NE C B := «lemma:inequalitysymmetric» B C h12
  have h14 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE B A) ∧ (NE C B) ∧ (NE C A) := ⟨h4, h12, h8, h5, h13, h9⟩
  exact h14

end Euclid
