import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_centerunique
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_radiusunique

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:outsidecircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : OC A J) :
    LT P Q E A := by
  obtain ⟨R, F, S, T, h4⟩ := id h3
  have h5 : CI J F S T := h4.1
  have h6 : BE F R A := h4.2.1
  have h7 : EE F R S T := h4.2.2
  have h8 : F = E := «lemma:centerunique» J F S T E P Q h5 h1
  have h9 : E = F := «lemma:equalitysymmetric» F E h8
  have h10 : E = F := «lemma:equalitysymmetric» F E h8
  have h11 : NE F R := («lemma:betweennotequal» F R A h6).2.1
  have h16 : NE S T := by
    intro h12
    have h13 : EE F R T T := by subst h12; exact h7
    have h14 : NE T T := «axiom:nocollapse» F R T T h11 h13
    have h15 : T = T := «cn:equalityreflexive» T
    exact h14 h15
  have h17 : CI J E S T := by subst h8; exact h5
  have h18 : EE P Q S T := «lemma:radiusunique» P Q S T J E E h2 h16 h1 h17
  have h19 : EE S T P Q := «lemma:congruencesymmetric» P Q S T h18
  have h20 : BE E R A := by subst h8; exact h6
  have h21 : EE E R S T := by subst h8; exact h7
  have h22 : LT S T E A := ⟨R, h20, h21⟩
  have h23 : LT P Q E A := «lemma:lessthancongruence2» S T E A P Q h22 h19
  exact h23

end Euclid
