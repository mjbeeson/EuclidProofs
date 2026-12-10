import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_outerconnectivity

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trichotomy1» (A B C D : 𝕄) (h1 : ¬(LT A B C D)) (h2 : ¬(LT C D A B)) (h3 : NE A B) (h4 : NE C D) :
    EE A B C D := by
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h3
  obtain ⟨P, h6⟩ := «lemma:extension» B A A B h5 h3
  have h7 : BE B A P := h6.1
  have h8 : BE P A B := «axiom:betweennesssymmetry» B A P h7
  have h9 : NE A P := («lemma:betweennotequal» B A P h7).1
  have h10 : NE P A := «lemma:inequalitysymmetric» A P h9
  obtain ⟨E, h11⟩ := «lemma:extension» P A C D h10 h4
  have h12 : BE P A E := h11.1
  have h13 : EE A E C D := h11.2
  have h18 : ¬(BE A B E) := by
    intro h14
    have h15 : EE A B A B := «cn:congruencereflexive» A B
    have h16 : LT A B A E := ⟨B, h14, h15⟩
    have h17 : LT A B C D := «lemma:lessthancongruence» A B A E C D h16 h13
    exact h1 h17
  have h21 : ¬(BE A E B) := by
    intro h19
    have h20 : LT C D A B := ⟨E, h19, h13⟩
    exact h2 h20
  have h22 : E = B := «lemma:outerconnectivity» P A E B h12 h8 h21 h18
  have h23 : EE A B A B := «cn:congruencereflexive» A B
  have h24 : EE A B A E := by subst h22; exact h23
  have h25 : EE A E C D := h11.2
  have h26 : EE A B C D := «lemma:congruencetransitive» A B A E C D h24 h25
  exact h26

end Euclid
