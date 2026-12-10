import EuclidAuto.Basic
import EuclidAuto.L_equalanglessymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angledistinct» (A B C a b c : 𝕄) (h1 : EA A B C a b c) :
    (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE a b) ∧ (NE b c) ∧ (NE a c) := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h2'⟩ := id h1
  have h2 : NC A B C := h2'.2.2.2.2.2.2.2
  have h5 : NE A B := by
    intro h3
    have h4 : CO A B C := Or.inl h3
    exact nc_co_false h2 h4
  have h8 : NE B C := by
    intro h6
    have h7 : CO A B C := Or.inr (Or.inr (Or.inl h6))
    exact nc_co_false h2 h7
  have h11 : NE A C := by
    intro h9
    have h10 : CO A B C := Or.inr (Or.inl h9)
    exact nc_co_false h2 h10
  have h12 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h1
  obtain ⟨v5_U, v6_V, v7_u, v8_v, h13'⟩ := id h12
  have h13 : NC a b c := h13'.2.2.2.2.2.2.2
  have h16 : NE a b := by
    intro h14
    have h15 : CO a b c := Or.inl h14
    exact nc_co_false h13 h15
  have h19 : NE b c := by
    intro h17
    have h18 : CO a b c := Or.inr (Or.inr (Or.inl h17))
    exact nc_co_false h13 h18
  have h22 : NE a c := by
    intro h20
    have h21 : CO a b c := Or.inr (Or.inl h20)
    exact nc_co_false h13 h21
  have h23 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE a b) ∧ (NE b c) ∧ (NE a c) := ⟨h5, h8, h11, h16, h19, h22⟩
  exact h23

end Euclid
