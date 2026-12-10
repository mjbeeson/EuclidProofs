import EuclidAuto.Basic
import EuclidAuto.L_centerunique
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_radiusunique
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oncircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : ON A J) :
    EE E A P Q := by
  obtain ⟨S, T, C, h4⟩ := id h3
  have h8 : E = C := «lemma:centerunique» J E P Q C S T h1 (by bk)
  have h17 : NE E A := by
    intro h10
    have h12 : EE C E S T := by have hr := (show EE C A S T by bk); subst h10; exact hr
    have h14 : EE S T E E := by have hr := (show EE S T C E by bk); subst h8; exact hr
    have h15 : NE E E := «axiom:nocollapse» S T E E (by bk) h14
    exact h15 (show E = E by bk)
  have h18 : EE E A S T := by have hr := (show EE C A S T by bk); subst h8; exact hr
  have h19 : NE S T := «axiom:nocollapse» E A S T h17 h18
  have h20 : EE P Q S T := «lemma:radiusunique» P Q S T J E C h2 h19 h1 (by bk)
  have h23 : EE A E P Q := «lemma:congruencetransitive» A E S T P Q (by bk) (by bk)
  exact (show EE E A P Q by bk)

end Euclid
