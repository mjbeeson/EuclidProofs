import EuclidLean.Basic
import EuclidLean.L_centerunique
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_radiusunique

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oncircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : ON A J) :
    EE E A P Q := by
  obtain ⟨S, T, C, h4⟩ := id h3
  have h5 : CI J C S T := h4.1
  have h6 : EE C A S T := h4.2.1
  have h7 : NE S T := h4.2.2
  have h8 : E = C := «lemma:centerunique» J E P Q C S T h1 h5
  have h9 : C = E := «lemma:equalitysymmetric» E C h8
  have h17 : NE E A := by
    intro h10
    have h11 : A = E := «lemma:equalitysymmetric» E A h10
    have h12 : EE C E S T := by subst h10; exact h6
    have h13 : EE S T C E := «lemma:congruencesymmetric» C E S T h12
    have h14 : EE S T E E := by subst h8; exact h13
    have h15 : NE E E := «axiom:nocollapse» S T E E h7 h14
    have h16 : E = E := «cn:equalityreflexive» E
    exact h15 h16
  have h18 : EE E A S T := by subst h8; exact h6
  have h19 : NE S T := «axiom:nocollapse» E A S T h17 h18
  have h20 : EE P Q S T := «lemma:radiusunique» P Q S T J E C h2 h19 h1 h5
  have h21 : EE S T P Q := «lemma:congruencesymmetric» P Q S T h20
  have h22 : EE A E S T := («lemma:congruenceflip» E A S T h18).2.1
  have h23 : EE A E P Q := «lemma:congruencetransitive» A E S T P Q h22 h21
  have h24 : EE E A P Q := («lemma:congruenceflip» A E P Q h23).2.1
  exact h24

end Euclid
