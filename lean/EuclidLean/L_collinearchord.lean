import EuclidLean.Basic
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oncircle

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearchord» (J E P Q A D G : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : ON A J) (h4 : ON D J) (h5 : ON G J) (h6 : NE A D) (h7 : CO A D G) :
    (G = A) ∨ (G = D) := by
  have h8 : A = A := «cn:equalityreflexive» A
  have h9 : D = D := «cn:equalityreflexive» D
  have h10 : CO A D A := Or.inr (Or.inl h8)
  have h11 : CO A D D := Or.inr (Or.inr (Or.inl h9))
  have h12 : EE E A P Q := «lemma:oncircle» J E P Q A h1 h2 h3
  have h13 : EE E D P Q := «lemma:oncircle» J E P Q D h1 h2 h4
  have h14 : EE E G P Q := «lemma:oncircle» J E P Q G h1 h2 h5
  have h15 : EE P Q E A := «lemma:congruencesymmetric» E A P Q h12
  have h16 : EE E D E A := «lemma:congruencetransitive» E D P Q E A h13 h15
  have h17 : EE E G E A := «lemma:congruencetransitive» E G P Q E A h14 h15
  have h18 : EE E A E D := «lemma:congruencesymmetric» E D E A h16
  have h19 : EE E A E G := «lemma:congruencesymmetric» E G E A h17
  have h20 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h3
  have h21 : NE A E := «lemma:inequalitysymmetric» E A h20
  have h22 : NE E D := «lemma:centernotoncircle» J E P Q D h1 h4
  have h23 : NE E G := «lemma:centernotoncircle» J E P Q G h1 h5
  have h32 : (G = A) ∨ (G = D) := by
    have hf : (¬((G = A) ∨ (G = D))) → False := by
      intro h24
      have h25 : (NE G A) ∧ (NE G D) := ⟨fun h => h24 (Or.inl h), fun h => h24 (Or.inr (h))⟩
      have h26 : NE G A := h25.1
      have h27 : NE G D := h25.2
      have h28 : NE A G := «lemma:inequalitysymmetric» G A h26
      have h29 : NE D G := «lemma:inequalitysymmetric» G D h27
      have h30 : NC A D G := «lemma:circleNC» E A D G h18 h19 h21 h6 h28 h29
      have h31 : CO A D G := h7
      exact nc_co_false h30 h31
    exact Classical.byContradiction hf
  exact h32

end Euclid
