import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_26B
import EuclidAuto.PropIII_29
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.29A» (J G P Q A B C D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : ON E J) (h7 : ON F J) (h8 : NC B C A) (h9 : NC E F D) (h10 : EA B A C E D F) :
    EE B C E F := by
  obtain ⟨m, h12⟩ := «proposition:10» B C (by bk)
  have h14 : IC m J := «proposition:III.02» J G P Q B C m h1 h3 h4 (by bk)
  have h16 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h17 : CO B m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B m C by bk)))))
  have h20 : NC B m A := «lemma:NChelper» B C A B m h8 h16 (by bk) (by bk)
  obtain ⟨x, K, h23⟩ := «postulate:line-circle» J G P Q m A h1 h14 (by bk)
  have h26 : OS A B C K := ⟨m, (show BE A m K by bk), (show CO B C m by bk), h8⟩
  obtain ⟨n, h28⟩ := «proposition:10» E F (by bk)
  have h30 : IC n J := «proposition:III.02» J G P Q E F n h1 h6 h7 (by bk)
  have h32 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h33 : CO E n F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E n F by bk)))))
  have h36 : NC E n D := «lemma:NChelper» E F D E n h9 h32 (by bk) (by bk)
  obtain ⟨y, L, h39⟩ := «postulate:line-circle» J G P Q n D h1 h30 (by bk)
  have h42 : OS D E F L := ⟨n, (show BE D n L by bk), (show CO E F n by bk), h9⟩
  have h43 : ES B K C E L F := «proposition:III.26B» J G P Q J G A B C K D E F L h1 h1 h2 h3 h4 (by bk) h5 h6 h7 (by bk) h26 h42 h10
  have h44 : EE B C E F := «proposition:III.29» J G P Q J G B C K E F L h1 h1 h3 h4 (by bk) h6 h7 (by bk) h43
  exact h44

end Euclid
