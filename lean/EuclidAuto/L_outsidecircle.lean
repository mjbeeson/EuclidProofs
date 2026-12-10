import EuclidAuto.Basic
import EuclidAuto.L_centerunique
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_radiusunique
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:outsidecircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : OC A J) :
    LT P Q E A := by
  obtain ⟨R, F, S, T, h4⟩ := id h3
  have h8 : F = E := «lemma:centerunique» J F S T E P Q (by bk) h1
  have h16 : NE S T := by
    intro h12
    have h13 : EE F R T T := by have hr := (show EE F R S T by bk); subst h12; exact hr
    have h14 : NE T T := «axiom:nocollapse» F R T T (by bk) h13
    exact h14 (show T = T by bk)
  have h17 : CI J E S T := by have hr := (show CI J F S T by bk); subst h8; exact hr
  have h18 : EE P Q S T := «lemma:radiusunique» P Q S T J E E h2 h16 h1 h17
  have h20 : BE E R A := by have hr := (show BE F R A by bk); subst h8; exact hr
  have h21 : EE E R S T := by have hr := (show EE F R S T by bk); subst h8; exact hr
  have h22 : LT S T E A := ⟨R, h20, h21⟩
  have h23 : LT P Q E A := «lemma:lessthancongruence2» S T E A P Q h22 (by bk)
  exact h23

end Euclid
