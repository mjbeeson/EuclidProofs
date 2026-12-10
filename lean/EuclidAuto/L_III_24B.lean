import EuclidAuto.Basic
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_24A
import EuclidAuto.L_NChelper
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_extension
import EuclidAuto.L_planeseparation
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_supplements2
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.24B» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) (h11 : OS G A C B) :
    EE P Q R S := by
  obtain ⟨T, h12⟩ := id h11
  have h14 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h16 : NC A B C := «lemma:equalanglesNC» D E F A B C (by bk)
  have h23 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h24 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h25 : NE P Q := «axiom:nocollapse» G A P Q h23 h24
  obtain ⟨N, h26⟩ := «proposition:10» A C (by bk)
  have h28 : IC N J := «proposition:III.02» J G P Q A C N h1 h2 h4 (by bk)
  have h30 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h31 : CO A N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A N C by bk)))))
  have h34 : NC A N G := «lemma:NChelper» A C G A N (by bk) h30 (by bk) (by bk)
  obtain ⟨Z, h37⟩ := «lemma:extension» G N G N (by bk) (by bk)
  obtain ⟨I, W, h41⟩ := «postulate:line-circle» J G P Q N Z h1 h28 (by bk)
  have h45 : RA N G W := ⟨Z, (show BE Z N W by bk), (show BE Z N G by bk)⟩
  have h46 : SS G G A C := «lemma:samesidereflexive» A C G (by bk)
  have h47 : SS G W A C := «lemma:sameside2» G G A C N W h46 h31 h45
  have h49 : OS W A C B := «lemma:planeseparation» W G A C B (by bk) h11
  obtain ⟨X, h50⟩ := id h49
  have h53 : IC X J := «proposition:III.02» J G P Q W B X h1 (by bk) h3 (by bk)
  have h54 : BE A X C := «lemma:III.02converse» J G P Q A C X h1 h25 h2 h4 (by bk) (by bk) h53
  have h56 : CR A C B W := ⟨X, h54, (show BE B X W by bk)⟩
  have h57 : RT A B C A W C := «proposition:III.22» J G P Q A B C W h1 h2 h3 h4 (by bk) h56 (by bk) (by bk)
  obtain ⟨M, h58⟩ := «proposition:10» D F (by bk)
  have h60 : IC M K := «proposition:III.02» K H R S D F M h5 h6 h8 (by bk)
  have h62 : CO D F D := Or.inr (Or.inl (show D = D by bk))
  have h63 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D M F by bk)))))
  have h67 : NC D M E := «lemma:NChelper» D F E D M (by bk) h62 (by bk) (by bk)
  obtain ⟨y, V, h70⟩ := «postulate:line-circle» K H R S M E h5 h60 (by bk)
  have h73 : CR D F E V := ⟨M, (show BE D M F by bk), (show BE E M V by bk)⟩
  have h74 : RT D E F D V F := «proposition:III.22» K H R S D E F V h5 h6 h7 h8 (by bk) h73 (by bk) (by bk)
  have h75 : EA A W C D V F := («lemma:supplements2» A B C A W C D E F D V F h57 h10 h74).1
  have h76 : EE P Q R S := «lemma:III.24A» J G P Q A W C K H R S D V F h1 h2 (by bk) h4 h5 h6 (by bk) h8 h9 h75 h47
  exact h76

end Euclid
