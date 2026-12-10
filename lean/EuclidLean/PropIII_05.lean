import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_oncircle
import EuclidLean.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.05» (J E C K H F G : 𝕄) (h1 : CI J E E C) (h2 : CI K H H C) (h3 : ON C J) (h4 : ON C K) (h5 : ON F J) (h6 : ON G K) (h7 : BE E F G) :
    NE E H := by
  have h8 : NE E F := («lemma:betweennotequal» E F G h7).2.1
  have h9 : NE E G := («lemma:betweennotequal» E F G h7).2.2
  have h10 : ¬(EE E F E G) := «lemma:partnotequalwhole» E F G h7
  have h11 : NE E C := «lemma:centernotoncircle» J E E C C h1 h3
  have h22 : NE E H := by
    intro h12
    have h13 : CI K E E C := by subst h12; exact h2
    have h14 : ON G K := h6
    have h15 : NE E C := h11
    have h16 : EE E G E C := «lemma:oncircle» K E E C G h13 h15 h14
    have h17 : EE E C E G := «lemma:congruencesymmetric» E G E C h16
    have h18 : CI J E E C := h1
    have h19 : ON F J := h5
    have h20 : EE E F E C := «lemma:oncircle» J E E C F h18 h15 h19
    have h21 : EE E F E G := «lemma:congruencetransitive» E F E C E G h20 h17
    exact h10 h21
  exact h22

end Euclid
