import EuclidLean.Basic
import EuclidLean.L_26helper
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_trichotomy1
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:26B» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EA A B C D E F) (h4 : EA B C A E F D) (h5 : EE A B D E) :
    (EE B C E F) ∧ (EE A C D F) ∧ (EA B A C E D F) := by
  have h6 : ¬(LT E F B C) := «lemma:26helper» A B C D E F h1 h3 h4 h5
  have h7 : EA D E F A B C := «lemma:equalanglessymmetric» A B C D E F h3
  have h8 : EA E F D B C A := «lemma:equalanglessymmetric» B C A E F D h4
  have h9 : EE D E A B := «lemma:congruencesymmetric» A B D E h5
  have h10 : ¬(LT B C E F) := «lemma:26helper» D E F A B C h2 h7 h8 h9
  have h14 : NE B C := by
    intro h11
    have h12 : CO A B C := Or.inr (Or.inr (Or.inl h11))
    have h13 : NC A B C := h1
    exact nc_co_false h13 h12
  have h18 : NE E F := by
    intro h15
    have h16 : CO D E F := Or.inr (Or.inr (Or.inl h15))
    have h17 : NC D E F := h2
    exact nc_co_false h17 h16
  have h19 : EE B C E F := «lemma:trichotomy1» B C E F h10 h6 h14 h18
  have h20 : EE B A E D := («lemma:congruenceflip» A B D E h5).1
  have h21 : (EE A C D F) ∧ (EA B A C E D F) ∧ (EA B C A E F D) := «proposition:04» B A E D C F h20 h19 h3
  have h22 : EE A C D F := h21.1
  have h23 : EA B A C E D F := h21.2.1
  have h24 : (EE B C E F) ∧ (EE A C D F) ∧ (EA B A C E D F) := ⟨h19, h22, h23⟩
  exact h24

end Euclid
