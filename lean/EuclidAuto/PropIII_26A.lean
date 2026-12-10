import EuclidAuto.Basic
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_20D
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_extension
import EuclidAuto.L_planeseparation
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_supplements2
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.26A» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : OS G B C K) (h10 : OS H E F L) (h11 : EA B G C E H F) :
    ES B K C E L F := by
  have h12 : NC E H F := «lemma:equalanglesNC» B G C E H F h11
  have h14 : NC B G C := «lemma:equalanglesNC» E H F B G C (by bk)
  have h17 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h18 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h19 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h20 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h22 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h17 (by bk)
  have h24 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h18 (by bk)
  have h25 : EE B C E F := («proposition:04» G B H E C F h22 h24 h11).1
  obtain ⟨N, h26⟩ := «proposition:10» B C (by bk)
  have h28 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 (by bk)
  have h30 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h31 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B N C by bk)))))
  have h35 : NC B N G := «lemma:NChelper» B C G B N (by bk) h30 (by bk) (by bk)
  obtain ⟨Z, h38⟩ := «lemma:extension» G N G N (by bk) (by bk)
  obtain ⟨I, A, h42⟩ := «postulate:line-circle» J G P Q N Z h1 h28 (by bk)
  have h46 : RA N G A := ⟨Z, (show BE Z N A by bk), (show BE Z N G by bk)⟩
  have h47 : SS G G B C := «lemma:samesidereflexive» B C G (by bk)
  have h48 : SS G A B C := «lemma:sameside2» G G B C N A h47 h31 h46
  have h49 : DA B G C B A C := «lemma:III.20D» J G P Q A B C h1 (by bk) h3 h4 h48
  obtain ⟨S, h50⟩ := «proposition:10» E F (by bk)
  have h52 : IC S M := «proposition:III.02» M H P Q E F S h2 h6 h7 (by bk)
  have h54 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h55 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E S F by bk)))))
  have h59 : NC E S H := «lemma:NChelper» E F H E S (by bk) h54 (by bk) (by bk)
  obtain ⟨W, h62⟩ := «lemma:extension» H S H S (by bk) (by bk)
  obtain ⟨U, D, h66⟩ := «postulate:line-circle» M H P Q S W h2 h52 (by bk)
  have h70 : RA S H D := ⟨W, (show BE W S D by bk), (show BE W S H by bk)⟩
  have h71 : SS H H E F := «lemma:samesidereflexive» E F H (by bk)
  have h72 : SS H D E F := «lemma:sameside2» H H E F S D h71 h55 h70
  have h73 : DA E H F E D F := «lemma:III.20D» M H P Q D E F h2 (by bk) h6 h7 h72
  have h74 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h49
  have h75 : AS B A C B A C E H F := «lemma:angleaddition2» B A C B A C B G C E H F h74 h11
  have h76 : DA E H F B A C := «lemma:doublesum» B A C E H F h75
  have h77 : EA E D F B A C := «lemma:anglebisectorunique» E H F E D F B A C h73 h76
  have h80 : OS A B C K := «lemma:planeseparation» A G B C K (by bk) h9
  obtain ⟨X, h81⟩ := id h80
  have h85 : IC X J := «proposition:III.02» J G P Q A K X h1 (by bk) h5 (by bk)
  have h86 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h87 : NE P Q := «axiom:nocollapse» G B P Q h86 h17
  have h88 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h87 h3 h4 (by bk) (by bk) h85
  have h89 : CR B C A K := ⟨X, h88, (show BE A X K by bk)⟩
  have h93 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h3 (by bk) h4 h5 h89 (by bk) (by bk)
  have h95 : OS D E F L := «lemma:planeseparation» D H E F L (by bk) h10
  obtain ⟨Y, h96⟩ := id h95
  have h100 : IC Y M := «proposition:III.02» M H P Q D L Y h2 (by bk) h8 (by bk)
  have h101 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h87 h6 h7 (by bk) (by bk) h100
  have h102 : CR E F D L := ⟨Y, h101, (show BE D Y L by bk)⟩
  have h106 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h6 (by bk) h7 h8 h102 (by bk) (by bk)
  have h107 : EA B K C E L F := («lemma:supplements2» B A C B K C E D F E L F h93 (by bk) h106).1
  have h109 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h3, h5, h4, h2, h6, h8, h7, (show EE P Q P Q by bk), h25, h107⟩
  exact h109

end Euclid
