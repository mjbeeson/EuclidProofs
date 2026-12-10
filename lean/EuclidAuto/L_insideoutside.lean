import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_7a
import EuclidAuto.L_collinear4
import EuclidAuto.L_insidenoton
import EuclidAuto.L_nothreeoncircle
import EuclidAuto.L_outsidesecant
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insideoutside» (J E P Q A B C : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : IC A J) (h4 : ON B J) (h5 : BE A B C) :
    OC C J := by
  have h11 : NE A B := by
    intro h8
    have h9 : ON A J := by subst h8; exact h4
    have h10 : ¬(ON A J) := «lemma:insidenoton» J E P Q A h1 h3 h2
    exact h10 h9
  obtain ⟨X, Y, h20⟩ := «postulate:line-circle» J E P Q A B h1 h3 (by bk)
  have h34 : CO A B Y := Or.inr (Or.inr (Or.inr (Or.inl (show BE B A Y by bk))))
  have h37 : CO B X Y := «lemma:collinear4» A B X Y (by bk) h34 h11
  have h45 : B = X := «lemma:nothreeoncircle» J E P Q Y B X h1 h2 (by bk) h4 (by bk) (by bk) (by bk) (by bk)
  have h49 : BE Y B C := «lemma:3.7a» Y A B C (by bk) h5
  have h50 : BE Y A C := «lemma:3.6b» Y A B C (by bk) h49
  have h62 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h63 : CO B Y C := «lemma:collinear4» A B Y C h34 h62 h11
  have h70 : ¬(BE B C Y) := by
    intro h67
    have h68 : BE Y C Y := «lemma:3.7a» Y B C Y h49 h67
    have h69 : ¬(BE Y C Y) := «axiom:betweennessidentity» Y C
    exact h69 h68
  have h76 : LT P Q E C := «lemma:outsidesecant» J E P Q B Y C h1 h2 h4 (by bk) (by bk) h63 (by bk) (by bk) h70
  obtain ⟨Z, h83⟩ := id h76
  have h86 : OC C J := ⟨Z, E, P, Q, h1, (show BE E Z C by bk), (show EE E Z P Q by bk)⟩
  exact h86

end Euclid
