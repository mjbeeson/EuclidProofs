import EuclidLean.Basic
import EuclidLean.L_centerunique
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_oncircle

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:centernotoncircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) :
    NE E A := by
  obtain ⟨S, T, F, h3⟩ := id h2
  have h4 : CI J F S T := h3.1
  have h5 : EE F A S T := h3.2.1
  have h6 : NE S T := h3.2.2
  have h7 : F = E := «lemma:centerunique» J F S T E P Q h4 h1
  have h8 : CI J E S T := by subst h7; exact h4
  have h9 : EE E A S T := «lemma:oncircle» J E S T A h8 h6 h2
  have h10 : EE S T E A := «lemma:congruencesymmetric» E A S T h9
  have h11 : NE E A := «axiom:nocollapse» S T E A h6 h10
  exact h11

end Euclid
