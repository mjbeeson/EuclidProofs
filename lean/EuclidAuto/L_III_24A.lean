import EuclidAuto.Basic
import EuclidAuto.L_III_20D
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_angledistinct
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray5
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.Prop23C
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_10
import EuclidAuto.PropIII_23
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.24A» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) (h11 : SS G B A C) :
    EE P Q R S := by
  obtain ⟨c, a, b, h12⟩ := id h11
  have h15 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h18 : DA A G C A B C := «lemma:III.20D» J G P Q B A C h1 h3 h2 h4 h11
  obtain ⟨T, U, h21⟩ := «proposition:23C» D F C A G E (by bk) (by bk) (by bk)
  have h25 : NE T D := («lemma:angledistinct» T D U C A G (by bk)).1
  have h27 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  obtain ⟨V, h29⟩ := «lemma:layoff» D T A G (by bk) (by bk)
  have h33 : RA D U F := «lemma:ray5» D F U (by bk)
  have h34 : EA C A G V D F := «lemma:equalangleshelper» C A G T D U V F (by bk) (by bk) h33
  have h35 : NC V D F := «lemma:equalanglesNC» C A G V D F h34
  have h37 : EA C A G F D V := «lemma:equalanglestransitive» C A G V D F F D V h34 (by bk)
  have h39 : EE C G F V := («proposition:04» A C D F G V h9 (by bk) h37).1
  have h40 : EA A G C D V F := («proposition:04» A C D F G V h9 (by bk) h37).2.2
  have h43 : CO D D F := Or.inl (show D = D by bk)
  have h44 : SS E V D F := «lemma:sameside2» E T D F D V (by bk) h43 (by bk)
  have h45 : NE D V := «lemma:raystrict» D T V (by bk)
  obtain ⟨L, h47⟩ := «postulate:Euclid3» V D (by bk)
  have h49 : ON D L := ⟨V, D, V, h47, (show EE V D V D by bk), (show NE V D by bk)⟩
  have h50 : EE G A G C := «lemma:radiiequal» J G P Q A C h1 h2 h4
  have h54 : EE V F G A := «lemma:congruencetransitive» V F G C G A (by bk) (by bk)
  have h57 : EE V F V D := «lemma:congruencetransitive» V F G A V D h54 (by bk)
  have h58 : ON F L := ⟨V, D, V, h47, h57, (show NE V D by bk)⟩
  obtain ⟨N, h59⟩ := «proposition:10» D F (by bk)
  have h61 : IC N L := «proposition:III.02» L V V D D F N h47 h49 h58 (by bk)
  obtain ⟨o, m, n, h62⟩ := id h44
  have h64 : CO F D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h66 : CO D N F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D N F by bk)))))
  have h69 : NC D N V := «lemma:NChelper» D F V D N (by bk) (by bk) (by bk) (by bk)
  obtain ⟨Z, h72⟩ := «lemma:extension» V N V N (by bk) (by bk)
  obtain ⟨I, W, h76⟩ := «postulate:line-circle» L V V D N Z h47 h61 (by bk)
  have h80 : RA N V W := ⟨Z, (show BE Z N W by bk), (show BE Z N V by bk)⟩
  have h81 : SS V V D F := «lemma:samesidereflexive» D F V (by bk)
  have h82 : SS V W D F := «lemma:sameside2» V V D F N W h81 h66 h80
  have h83 : SS E W D F := «lemma:samesidetransitive» E V D F W h44 h82
  have h84 : DA D V F D W F := «lemma:III.20D» L V V D W D F h47 (by bk) h49 h58 h82
  have h85 : AS A B C A B C A G C := «lemma:doublesum2» A G C A B C h18
  have h86 : AS A B C A B C D V F := «lemma:angleaddition2» A B C A B C A G C D V F h85 h40
  have h87 : DA D V F A B C := «lemma:doublesum» A B C D V F h86
  have h88 : EA D W F A B C := «lemma:anglebisectorunique» D V F D W F A B C h84 h87
  have h89 : EA D W F D E F := «lemma:equalanglestransitive» D W F A B C D E F h88 h10
  have h90 : ON W K := «proposition:III.23» K H R S D F E W h5 h6 h8 h7 h83 h89
  have h91 : NE H D := «lemma:centernotoncircle» K H R S D h5 h6
  obtain ⟨M, h92⟩ := «postulate:Euclid3» H D h91
  have h94 : ON D M := ⟨H, D, H, h92, (show EE H D H D by bk), h91⟩
  have h95 : EE H D H F := «lemma:radiiequal» K H R S D F h5 h6 h8
  have h97 : ON F M := ⟨H, D, H, h92, (show EE H F H D by bk), h91⟩
  have h98 : EE H D H W := «lemma:radiiequal» K H R S D W h5 h6 h90
  have h100 : ON W M := ⟨H, D, H, h92, (show EE H W H D by bk), h91⟩
  obtain ⟨u, s, t, h102⟩ := (show SS W E D F by bk)
  have h106 : V = H := «proposition:III.10» L V D M H F W h47 h92 h58 (by bk) h97 h100 (by bk) (by bk) (by bk)
  have h107 : EE H D R S := «axiom:circle-center-radius» K H R S D h5 h6
  have h109 : EE V D R S := by subst h106; exact h107
  have h110 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h112 : EE P Q V D := «lemma:congruencetransitive» P Q G A V D (by bk) (by bk)
  have h113 : EE P Q R S := «lemma:congruencetransitive» P Q V D R S h112 h109
  exact h113

end Euclid
