import EuclidLean.Basic
import EuclidLean.L_10_12
import EuclidLean.L_8_3
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.Prop07

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:erectedperpendicularunique» (A B C E : 𝕄) (h1 : RR A B C) (h2 : RR A B E) (h3 : SS C E A B) :
    RA B C E := by
  obtain ⟨D, h4⟩ := id h1
  have h5 : NE B C := h4.2.2.2
  obtain ⟨v1_X, h6'⟩ := id h2
  have h6 : NE B E := h6'.2.2.2
  obtain ⟨H, h7⟩ := «lemma:layoff» B E B C h6 h5
  have h8 : RA B E H := h7.1
  have h9 : EE B H B C := h7.2
  have h10 : B = B := «cn:equalityreflexive» B
  have h11 : CO A B B := Or.inr (Or.inr (Or.inl h10))
  have h12 : SS C H A B := «lemma:sameside2» C E A B B H h3 h11 h8
  have h13 : RR A B H := «lemma:8.3» A B E H h2 h8
  have h14 : EE B C B H := «lemma:congruencesymmetric» B H B C h9
  have h15 : EE A C A H := «lemma:10.12» A B C H h1 h13 h14
  have h16 : EE C A H A := («lemma:congruenceflip» A C A H h15).1
  have h17 : EE C B H B := («lemma:congruenceflip» B C B H h14).1
  have h21 : NE A B := by
    intro h18
    have h19 : CO A B C := Or.inl h18
    have h20 : NC A B C := «lemma:rightangleNC» A B C h1
    exact nc_co_false h20 h19
  have h22 : C = H := «proposition:07» A B C H h21 h16 h17 h12
  have h23 : RA B E C := by subst h22; exact h8
  have h24 : RA B C E := «lemma:ray5» B E C h23
  exact h24

end Euclid
