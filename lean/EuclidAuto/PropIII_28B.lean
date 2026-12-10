import EuclidAuto.Basic
import EuclidAuto.L_III_26C
import EuclidAuto.L_NChelper
import EuclidAuto.L_planeseparation
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_28A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.28B» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : EE B C E F) (h10 : SS G K B C) (h11 : SS H L E F) :
    ES B K C E L F := by
  obtain ⟨w, u, v, h12⟩ := id h10
  obtain ⟨N, h15⟩ := «proposition:10» B C (by bk)
  have h17 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 (by bk)
  have h19 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h20 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B N C by bk)))))
  have h23 : NC B N G := «lemma:NChelper» B C G B N (by bk) h19 (by bk) (by bk)
  obtain ⟨I, V, h26⟩ := «postulate:line-circle» J G P Q N G h1 h17 (by bk)
  have h29 : OS G B C V := ⟨N, (show BE G N V by bk), (show CO B C N by bk), (show NC B C G by bk)⟩
  obtain ⟨t, r, s, h30⟩ := id h11
  obtain ⟨S, h33⟩ := «proposition:10» E F (by bk)
  have h35 : IC S M := «proposition:III.02» M H P Q E F S h2 h6 h7 (by bk)
  have h37 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h38 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E S F by bk)))))
  have h41 : NC E S H := «lemma:NChelper» E F H E S (by bk) h37 (by bk) (by bk)
  obtain ⟨U, W, h44⟩ := «postulate:line-circle» M H P Q S H h2 h35 (by bk)
  have h47 : OS H E F W := ⟨S, (show BE H S W by bk), (show CO E F S by bk), (show NC E F H by bk)⟩
  have h48 : ES B V C E W F := «proposition:III.28A» J G P Q M H B C V E F W h1 h2 h3 h4 (by bk) h6 h7 (by bk) h9 h29 h47
  have h50 : OS K B C V := «lemma:planeseparation» K G B C V (by bk) h29
  have h52 : OS L E F W := «lemma:planeseparation» L H E F W (by bk) h47
  have h53 : ES B K C E L F := «lemma:III.26C» J G P Q M H K B C V L E F W h1 h2 h5 h3 h4 (by bk) h8 h6 h7 (by bk) h50 h52 h48
  exact h53

end Euclid
