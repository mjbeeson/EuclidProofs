import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_oncircle
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.05» (J E C K H F G : 𝕄) (h1 : CI J E E C) (h2 : CI K H H C) (h3 : ON C J) (h4 : ON C K) (h5 : ON F J) (h6 : ON G K) (h7 : BE E F G) :
    NE E H := by
  have h10 : ¬(EE E F E G) := «lemma:partnotequalwhole» E F G h7
  have h11 : NE E C := «lemma:centernotoncircle» J E E C C h1 h3
  have h22 : NE E H := by
    intro h12
    have h13 : CI K E E C := by subst h12; exact h2
    have h16 : EE E G E C := «lemma:oncircle» K E E C G h13 (by bk) (by bk)
    have h20 : EE E F E C := «lemma:oncircle» J E E C F (by bk) (by bk) (by bk)
    have h21 : EE E F E G := «lemma:congruencetransitive» E F E C E G h20 (by bk)
    exact h10 h21
  exact h22

end Euclid
