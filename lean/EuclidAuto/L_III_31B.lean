import EuclidAuto.Basic
import EuclidAuto.L_III_20D
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_halfangleisacute
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.31B» (J G P Q A B C : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : SS G A B C) :
    AC B A C := by
  have h6 : DA B G C B A C := «lemma:III.20D» J G P Q A B C h1 h2 h3 h4 h5
  obtain ⟨X, h7⟩ := id h6
  have h9 : NC B A C := «lemma:equalanglesNC» B G X B A C (by bk)
  have h10 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h6
  have h12 : AC B A C := «lemma:halfangleisacute» B A C B A C B G C h10 (by bk)
  exact h12

end Euclid
