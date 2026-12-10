import EuclidAuto.Basic
import EuclidAuto.L_III_02converse
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_supplements2
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.26C» (J G P Q M H A B C K D E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : ON K J) (h7 : ON D M) (h8 : ON E M) (h9 : ON F M) (h10 : ON L M) (h11 : OS A B C K) (h12 : OS D E F L) (h13 : ES B K C E L F) :
    ES B A C E D F := by
  obtain ⟨R, U, V, W, S, u, v, w, h14⟩ := id h13
  obtain ⟨X, h16⟩ := id h11
  have h20 : IC X J := «proposition:III.02» J G P Q A K X h1 h3 h6 (by bk)
  have h21 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h4
  have h22 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h4
  have h23 : NE P Q := «axiom:nocollapse» G B P Q h21 h22
  have h25 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h23 h4 h5 (by bk) (by bk) h20
  have h26 : CR B C A K := ⟨X, h25, (show BE A X K by bk)⟩
  have h30 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h4 h3 h5 h6 h26 (by bk) (by bk)
  obtain ⟨Y, h31⟩ := id h12
  have h35 : IC Y M := «proposition:III.02» M H P Q D L Y h2 h7 h10 (by bk)
  have h36 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h8
  have h38 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h23 h8 h9 (by bk) (by bk) h35
  have h39 : CR E F D L := ⟨Y, h38, (show BE D Y L by bk)⟩
  have h43 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h8 h7 h9 h10 h39 (by bk) (by bk)
  have h44 : RT B K C B A C := «lemma:RTsymmetric» B A C B K C h30
  have h45 : RT E L F E D F := «lemma:RTsymmetric» E D F E L F h43
  have h46 : EA B A C E D F := («lemma:supplements2» B K C B A C E L F E D F h44 (by bk) h45).1
  have h49 : ES B A C E D F := ⟨J, G, P, Q, M, H, P, Q, h1, h4, h3, h5, h2, h8, h7, h9, (show EE P Q P Q by bk), (show EE B C E F by bk), h46⟩
  exact h49

end Euclid
