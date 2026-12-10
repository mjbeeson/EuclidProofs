import EuclidLean.Basic
import EuclidLean.L_centerunique
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_radiusunique

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insidecircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : IC A J) :
    (A = E) ∨ (LT E A P Q) := by
  obtain ⟨C, S, T, h4⟩ := id h3
  have h5 : CI J C S T := h4.1
  have h6 : (A = C) ∨ (LT C A S T) := h4.2
  have h7 : E = C := «lemma:centerunique» J E P Q C S T h1 h5
  have h8 : C = E := «lemma:equalitysymmetric» E C h7
  have h27 : (A = E) ∨ (LT E A P Q) := by
    rcases h6 with h10 | h14
    · have h11 : A = E := by subst h7; exact h10
      have h12 : (A = E) ∨ (LT E A P Q) := Or.inl h11
      exact h12
    · have h15 : LT E A S T := by subst h7; exact h14
      have h16 : LT E A S T := by subst h7; exact h14
      have h22 : NE S T := by
        intro h17
        have h18 : LT C A T T := by subst h17; exact h14
        obtain ⟨R, h19⟩ := id h18
        have h20 : BE T R T := h19.1
        have h21 : ¬(BE T R T) := «axiom:betweennessidentity» T R
        exact h21 h20
      have h23 : EE S T P Q := «lemma:radiusunique» S T P Q J C E h22 h2 h5 h1
      have h24 : LT E A P Q := «lemma:lessthancongruence» E A S T P Q h16 h23
      have h25 : (A = E) ∨ (LT E A P Q) := Or.inr (h24)
      exact h25
  exact h27

end Euclid
