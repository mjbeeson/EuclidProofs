import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_III_20D
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_radiiequal
import EuclidLean.L_ray5
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.Prop23C
import EuclidLean.PropIII_02
import EuclidLean.PropIII_10
import EuclidLean.PropIII_23

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.24A» (J G P Q A B C K H R S D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : CI K H R S) (h6 : ON D K) (h7 : ON E K) (h8 : ON F K) (h9 : EE A C D F) (h10 : EA A B C D E F) (h11 : SS G B A C) :
    EE P Q R S := by
  obtain ⟨c, a, b, h12⟩ := id h11
  have h13 : NC A C G := h12.2.2.2.2.1
  have h14 : NC A C B := h12.2.2.2.2.2
  have h15 : NC D E F := «lemma:equalanglesNC» A B C D E F h10
  have h16 : NE D F := («lemma:NCdistinct» D E F h15).2.2.1
  have h17 : NE A C := («lemma:NCdistinct» A C B h14).1
  have h18 : DA A G C A B C := «lemma:III.20D» J G P Q B A C h1 h3 h2 h4 h11
  have h19 : NC C A G := («lemma:NCorder» A C G h13).1
  have h20 : NC D F E := («lemma:NCorder» D E F h15).2.2.2.1
  obtain ⟨T, U, h21⟩ := «proposition:23C» D F C A G E h16 h19 h20
  have h22 : RA D F U := h21.1
  have h23 : EA T D U C A G := h21.2.1
  have h24 : SS T E D F := h21.2.2
  have h25 : NE T D := («lemma:angledistinct» T D U C A G h23).1
  have h26 : NE D T := «lemma:inequalitysymmetric» T D h25
  have h27 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h28 : NE A G := «lemma:inequalitysymmetric» G A h27
  obtain ⟨V, h29⟩ := «lemma:layoff» D T A G h26 h28
  have h30 : RA D T V := h29.1
  have h31 : EE D V A G := h29.2
  have h32 : EA C A G T D U := «lemma:equalanglessymmetric» T D U C A G h23
  have h33 : RA D U F := «lemma:ray5» D F U h22
  have h34 : EA C A G V D F := «lemma:equalangleshelper» C A G T D U V F h32 h30 h33
  have h35 : NC V D F := «lemma:equalanglesNC» C A G V D F h34
  have h36 : EA V D F F D V := «lemma:ABCequalsCBA» V D F h35
  have h37 : EA C A G F D V := «lemma:equalanglestransitive» C A G V D F F D V h34 h36
  have h38 : EE A G D V := «lemma:congruencesymmetric» D V A G h31
  have h39 : EE C G F V := («proposition:04» A C D F G V h9 h38 h37).1
  have h40 : EA A G C D V F := («proposition:04» A C D F G V h9 h38 h37).2.2
  have h41 : SS E T D F := («lemma:samesidesymmetric» T E D F h24).1
  have h42 : D = D := «cn:equalityreflexive» D
  have h43 : CO D D F := Or.inl h42
  have h44 : SS E V D F := «lemma:sameside2» E T D F D V h41 h43 h30
  have h45 : NE D V := «lemma:raystrict» D T V h30
  have h46 : NE V D := «lemma:inequalitysymmetric» D V h45
  obtain ⟨L, h47⟩ := «postulate:Euclid3» V D h46
  have h48 : EE V D V D := «cn:congruencereflexive» V D
  have h49 : ON D L := ⟨V, D, V, h47, h48, h46⟩
  have h50 : EE G A G C := «lemma:radiiequal» J G P Q A C h1 h2 h4
  have h51 : EE G C G A := «lemma:congruencesymmetric» G A G C h50
  have h52 : EE G C V F := («lemma:congruenceflip» C G F V h39).1
  have h53 : EE V F G C := «lemma:congruencesymmetric» G C V F h52
  have h54 : EE V F G A := «lemma:congruencetransitive» V F G C G A h53 h51
  have h55 : EE V D G A := («lemma:congruenceflip» D V A G h31).1
  have h56 : EE G A V D := «lemma:congruencesymmetric» V D G A h55
  have h57 : EE V F V D := «lemma:congruencetransitive» V F G A V D h54 h56
  have h58 : ON F L := ⟨V, D, V, h47, h57, h46⟩
  obtain ⟨N, h59⟩ := «proposition:10» D F h16
  have h60 : BE D N F := h59.1
  have h61 : IC N L := «proposition:III.02» L V V D D F N h47 h49 h58 h60
  obtain ⟨o, m, n, h62⟩ := id h44
  have h63 : NC D F V := h62.2.2.2.2.2
  have h64 : CO F D D := Or.inr (Or.inr (Or.inl h42))
  have h65 : CO D F D := («lemma:collinearorder» F D D h64).1
  have h66 : CO D N F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
  have h67 : CO D F N := («lemma:collinearorder» D N F h66).2.2.2.1
  have h68 : NE D N := («lemma:betweennotequal» D N F h60).2.1
  have h69 : NC D N V := «lemma:NChelper» D F V D N h63 h65 h67 h68
  have h70 : NE N V := («lemma:NCdistinct» D N V h69).2.1
  have h71 : NE V N := «lemma:inequalitysymmetric» N V h70
  obtain ⟨Z, h72⟩ := «lemma:extension» V N V N h71 h71
  have h73 : BE V N Z := h72.1
  have h74 : NE N Z := («lemma:betweennotequal» V N Z h73).1
  have h75 : NE Z N := «lemma:inequalitysymmetric» N Z h74
  obtain ⟨I, W, h76⟩ := «postulate:line-circle» L V V D N Z h47 h61 h75
  have h77 : BE Z N W := h76.2.1
  have h78 : ON W L := h76.2.2.2.1
  have h79 : BE Z N V := «axiom:betweennesssymmetry» V N Z h73
  have h80 : RA N V W := ⟨Z, h77, h79⟩
  have h81 : SS V V D F := «lemma:samesidereflexive» D F V h63
  have h82 : SS V W D F := «lemma:sameside2» V V D F N W h81 h66 h80
  have h83 : SS E W D F := «lemma:samesidetransitive» E V D F W h44 h82
  have h84 : DA D V F D W F := «lemma:III.20D» L V V D W D F h47 h78 h49 h58 h82
  have h85 : AS A B C A B C A G C := «lemma:doublesum2» A G C A B C h18
  have h86 : AS A B C A B C D V F := «lemma:angleaddition2» A B C A B C A G C D V F h85 h40
  have h87 : DA D V F A B C := «lemma:doublesum» A B C D V F h86
  have h88 : EA D W F A B C := «lemma:anglebisectorunique» D V F D W F A B C h84 h87
  have h89 : EA D W F D E F := «lemma:equalanglestransitive» D W F A B C D E F h88 h10
  have h90 : ON W K := «proposition:III.23» K H R S D F E W h5 h6 h8 h7 h83 h89
  have h91 : NE H D := «lemma:centernotoncircle» K H R S D h5 h6
  obtain ⟨M, h92⟩ := «postulate:Euclid3» H D h91
  have h93 : EE H D H D := «cn:congruencereflexive» H D
  have h94 : ON D M := ⟨H, D, H, h92, h93, h91⟩
  have h95 : EE H D H F := «lemma:radiiequal» K H R S D F h5 h6 h8
  have h96 : EE H F H D := «lemma:congruencesymmetric» H D H F h95
  have h97 : ON F M := ⟨H, D, H, h92, h96, h91⟩
  have h98 : EE H D H W := «lemma:radiiequal» K H R S D W h5 h6 h90
  have h99 : EE H W H D := «lemma:congruencesymmetric» H D H W h98
  have h100 : ON W M := ⟨H, D, H, h92, h99, h91⟩
  have h101 : SS W E D F := («lemma:samesidesymmetric» E W D F h83).1
  obtain ⟨u, s, t, h102⟩ := id h101
  have h103 : NC D F W := h102.2.2.2.2.1
  have h104 : NE D W := («lemma:NCdistinct» D F W h103).2.2.1
  have h105 : NE F W := («lemma:NCdistinct» D F W h103).2.1
  have h106 : V = H := «proposition:III.10» L V D M H F W h47 h92 h58 h78 h97 h100 h16 h104 h105
  have h107 : EE H D R S := «axiom:circle-center-radius» K H R S D h5 h6
  have h108 : H = V := «lemma:equalitysymmetric» V H h106
  have h109 : EE V D R S := by subst h106; exact h107
  have h110 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h111 : EE P Q G A := «lemma:congruencesymmetric» G A P Q h110
  have h112 : EE P Q V D := «lemma:congruencetransitive» P Q G A V D h111 h56
  have h113 : EE P Q R S := «lemma:congruencetransitive» P Q V D R S h112 h109
  exact h113

end Euclid
