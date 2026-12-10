import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop23B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:23C» (A B D C E P : 𝕄) (h1 : NE A B) (h2 : NC D C E) (h3 : NC A B P) :
    ∃ X Y, (RA A B Y) ∧ (EA X A Y D C E) ∧ (SS X P A B) := by
  have h7 : NE P A := by
    intro h4
    have h5 : A = P := «lemma:equalitysymmetric» P A h4
    have h6 : CO A B P := Or.inr (Or.inl h5)
    exact nc_co_false h3 h6
  obtain ⟨Q, h8⟩ := «lemma:extension» P A P A h7 h7
  have h9 : BE P A Q := h8.1
  have h10 : A = A := «cn:equalityreflexive» A
  have h11 : CO A B A := Or.inr (Or.inl h10)
  have h20 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h12
      have h13 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h14 : CO Q A B := («lemma:collinearorder» A B Q h12).2.2.1
      have h15 : CO Q A P := («lemma:collinearorder» P A Q h13).2.2.2.2
      have h16 : NE A Q := («lemma:betweennotequal» P A Q h9).1
      have h17 : NE Q A := «lemma:inequalitysymmetric» A Q h16
      have h18 : CO A B P := «lemma:collinear4» Q A B P h14 h15 h17
      have h19 : NC A B P := h3
      exact nc_co_false h19 h18
    exact nc_of_not_co hf
  obtain ⟨F, G, h21⟩ := «proposition:23B» A B D C E Q h1 h2 h20
  have h22 : RA A B G := h21.1
  have h23 : EA F A G D C E := h21.2.1
  have h24 : OS F A B Q := h21.2.2
  obtain ⟨J, h25⟩ := id h24
  have h26 : BE F J Q := h25.1
  have h27 : CO A B J := h25.2.1
  have h28 : NC A B F := h25.2.2
  have h29 : BE P A Q := h8.1
  have h30 : SS F P A B := ⟨Q, J, A, h27, h11, h26, h29, h28, h3⟩
  have h31 : (RA A B G) ∧ (EA F A G D C E) ∧ (SS F P A B) := ⟨h22, h23, h30⟩
  exact ⟨F, G, h31⟩

end Euclid
