import EuclidAuto.Basic
import EuclidAuto.L_III_20D
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_samesidetransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.21A» (J F P Q A B D E : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : ON E J) (h6 : SS A E B D) (h7 : SS F A B D) :
    EA B A D B E D := by
  have h8 : DA B F D B A D := «lemma:III.20D» J F P Q A B D h1 h2 h3 h4 h7
  have h9 : SS F E B D := «lemma:samesidetransitive» F A B D E h7 h6
  have h10 : DA B F D B E D := «lemma:III.20D» J F P Q E B D h1 h5 h3 h4 h9
  have h11 : EA B A D B E D := «lemma:anglebisectorunique» B F D B A D B E D h8 h10
  exact h11

end Euclid
