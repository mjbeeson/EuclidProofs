import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray» (A B P : 𝕄) (h1 : RA A B P) (h2 : NE P B) (h3 : ¬(BE A P B)) :
    BE A B P := by
  have h4 : NE A B := «lemma:ray2» A B P h1
  obtain ⟨E, h5⟩ := id h1
  have h6 : BE E A P := h5.1
  have h7 : BE E A B := h5.2
  have h8 : NE A P := («lemma:betweennotequal» E A P h6).1
  obtain ⟨D, h9⟩ := «lemma:extension» A B A P h4 h8
  have h10 : BE A B D := h9.1
  have h11 : EE B D A P := h9.2
  have h12 : EE D B B D := «cn:equalityreverse» D B
  have h13 : EE D B A P := «lemma:congruencetransitive» D B B D A P h12 h11
  have h14 : BE D B A := «axiom:betweennesssymmetry» A B D h10
  have h15 : LT A P D A := ⟨B, h14, h13⟩
  have h16 : EE D A A D := «cn:equalityreverse» D A
  have h17 : LT A P A D := «lemma:lessthancongruence» A P D A A D h15 h16
  obtain ⟨F, h18⟩ := id h17
  have h19 : BE E A P := h5.1
  have h20 : BE A B D := h9.1
  have h21 : BE E A D := «lemma:3.7b» E A B D h7 h20
  have h22 : BE A F D := h18.1
  have h23 : BE E A F := «axiom:innertransitivity» E A D F h21 h22
  have h24 : EE A F A P := h18.2
  have h25 : EE A P A F := «lemma:congruencesymmetric» A F A P h24
  have h26 : P = F := «lemma:extensionunique» E A P F h19 h23 h25
  have h27 : BE A P D := by subst h26; exact h22
  have h28 : ¬(BE A P B) := h3
  have h32 : BE A B P := by
    have hf : (¬(BE A B P)) → False := by
      intro h29
      have h30 : B = P := «axiom:connectivity» A B D P h20 h27 h29 h28
      have h31 : NE B P := «lemma:inequalitysymmetric» P B h2
      exact h31 h30
    exact Classical.byContradiction hf
  exact h32

end Euclid
