import EuclidLean.Basic
import EuclidLean.L_III_02converse
import EuclidLean.L_III_20D
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements2
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.26A» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : OS G B C K) (h10 : OS H E F L) (h11 : EA B G C E H F) :
    ES B K C E L F := by
  have h12 : NC E H F := «lemma:equalanglesNC» B G C E H F h11
  have h13 : EA E H F B G C := «lemma:equalanglessymmetric» B G C E H F h11
  have h14 : NC B G C := «lemma:equalanglesNC» E H F B G C h13
  have h15 : NE B C := («lemma:NCdistinct» B G C h14).2.2.1
  have h16 : NE E F := («lemma:NCdistinct» E H F h12).2.2.1
  have h17 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h18 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h19 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h20 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h21 : EE P Q H E := «lemma:congruencesymmetric» H E P Q h19
  have h22 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h17 h21
  have h23 : EE P Q H F := «lemma:congruencesymmetric» H F P Q h20
  have h24 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h18 h23
  have h25 : EE B C E F := («proposition:04» G B H E C F h22 h24 h11).1
  obtain ⟨N, h26⟩ := «proposition:10» B C h15
  have h27 : BE B N C := h26.1
  have h28 : IC N J := «proposition:III.02» J G P Q B C N h1 h3 h4 h27
  have h29 : B = B := «cn:equalityreflexive» B
  have h30 : CO B C B := Or.inr (Or.inl h29)
  have h31 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27))))
  have h32 : CO B C N := («lemma:collinearorder» B N C h31).2.2.2.1
  have h33 : NE B N := («lemma:betweennotequal» B N C h27).2.1
  have h34 : NC B C G := («lemma:NCorder» B G C h14).2.2.2.1
  have h35 : NC B N G := «lemma:NChelper» B C G B N h34 h30 h32 h33
  have h36 : NE N G := («lemma:NCdistinct» B N G h35).2.1
  have h37 : NE G N := «lemma:inequalitysymmetric» N G h36
  obtain ⟨Z, h38⟩ := «lemma:extension» G N G N h37 h37
  have h39 : BE G N Z := h38.1
  have h40 : NE N Z := («lemma:betweennotequal» G N Z h39).1
  have h41 : NE Z N := «lemma:inequalitysymmetric» N Z h40
  obtain ⟨I, A, h42⟩ := «postulate:line-circle» J G P Q N Z h1 h28 h41
  have h43 : BE Z N A := h42.2.1
  have h44 : ON A J := h42.2.2.2.1
  have h45 : BE Z N G := «axiom:betweennesssymmetry» G N Z h39
  have h46 : RA N G A := ⟨Z, h43, h45⟩
  have h47 : SS G G B C := «lemma:samesidereflexive» B C G h34
  have h48 : SS G A B C := «lemma:sameside2» G G B C N A h47 h31 h46
  have h49 : DA B G C B A C := «lemma:III.20D» J G P Q A B C h1 h44 h3 h4 h48
  obtain ⟨S, h50⟩ := «proposition:10» E F h16
  have h51 : BE E S F := h50.1
  have h52 : IC S M := «proposition:III.02» M H P Q E F S h2 h6 h7 h51
  have h53 : E = E := «cn:equalityreflexive» E
  have h54 : CO E F E := Or.inr (Or.inl h53)
  have h55 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51))))
  have h56 : CO E F S := («lemma:collinearorder» E S F h55).2.2.2.1
  have h57 : NE E S := («lemma:betweennotequal» E S F h51).2.1
  have h58 : NC E F H := («lemma:NCorder» E H F h12).2.2.2.1
  have h59 : NC E S H := «lemma:NChelper» E F H E S h58 h54 h56 h57
  have h60 : NE S H := («lemma:NCdistinct» E S H h59).2.1
  have h61 : NE H S := «lemma:inequalitysymmetric» S H h60
  obtain ⟨W, h62⟩ := «lemma:extension» H S H S h61 h61
  have h63 : BE H S W := h62.1
  have h64 : NE S W := («lemma:betweennotequal» H S W h63).1
  have h65 : NE W S := «lemma:inequalitysymmetric» S W h64
  obtain ⟨U, D, h66⟩ := «postulate:line-circle» M H P Q S W h2 h52 h65
  have h67 : BE W S D := h66.2.1
  have h68 : ON D M := h66.2.2.2.1
  have h69 : BE W S H := «axiom:betweennesssymmetry» H S W h63
  have h70 : RA S H D := ⟨W, h67, h69⟩
  have h71 : SS H H E F := «lemma:samesidereflexive» E F H h58
  have h72 : SS H D E F := «lemma:sameside2» H H E F S D h71 h55 h70
  have h73 : DA E H F E D F := «lemma:III.20D» M H P Q D E F h2 h68 h6 h7 h72
  have h74 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h49
  have h75 : AS B A C B A C E H F := «lemma:angleaddition2» B A C B A C B G C E H F h74 h11
  have h76 : DA E H F B A C := «lemma:doublesum» B A C E H F h75
  have h77 : EA E D F B A C := «lemma:anglebisectorunique» E H F E D F B A C h73 h76
  have h78 : EA B A C E D F := «lemma:equalanglessymmetric» E D F B A C h77
  have h79 : SS A G B C := («lemma:samesidesymmetric» G A B C h48).1
  have h80 : OS A B C K := «lemma:planeseparation» A G B C K h79 h9
  obtain ⟨X, h81⟩ := id h80
  have h82 : BE A X K := h81.1
  have h83 : CO B C X := h81.2.1
  have h84 : NC B C A := h81.2.2
  have h85 : IC X J := «proposition:III.02» J G P Q A K X h1 h44 h5 h82
  have h86 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h87 : NE P Q := «axiom:nocollapse» G B P Q h86 h17
  have h88 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h87 h3 h4 h15 h83 h85
  have h89 : CR B C A K := ⟨X, h88, h82⟩
  have h90 : NC B A C := («lemma:NCorder» B C A h84).2.2.2.1
  have h91 : NE B A := («lemma:NCdistinct» B A C h90).1
  have h92 : NE A C := («lemma:NCdistinct» B A C h90).2.1
  have h93 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h3 h44 h4 h5 h89 h91 h92
  have h94 : SS D H E F := («lemma:samesidesymmetric» H D E F h72).1
  have h95 : OS D E F L := «lemma:planeseparation» D H E F L h94 h10
  obtain ⟨Y, h96⟩ := id h95
  have h97 : BE D Y L := h96.1
  have h98 : CO E F Y := h96.2.1
  have h99 : NC E F D := h96.2.2
  have h100 : IC Y M := «proposition:III.02» M H P Q D L Y h2 h68 h8 h97
  have h101 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h87 h6 h7 h16 h98 h100
  have h102 : CR E F D L := ⟨Y, h101, h97⟩
  have h103 : NC E D F := («lemma:NCorder» E F D h99).2.2.2.1
  have h104 : NE E D := («lemma:NCdistinct» E D F h103).1
  have h105 : NE D F := («lemma:NCdistinct» E D F h103).2.1
  have h106 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h6 h68 h7 h8 h102 h104 h105
  have h107 : EA B K C E L F := («lemma:supplements2» B A C B K C E D F E L F h93 h78 h106).1
  have h108 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h109 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h3, h5, h4, h2, h6, h8, h7, h108, h25, h107⟩
  exact h109

end Euclid
