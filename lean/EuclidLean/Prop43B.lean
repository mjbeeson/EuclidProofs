import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_sameside2
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_supplements2
import EuclidLean.Prop28D
import EuclidLean.Prop29C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:43B» (A B C D H E F G K : 𝕄) (h1 : PG A B C D) (h2 : BE A H D) (h3 : BE A E B) (h4 : BE D F C) (h5 : BE B G C) (h6 : PG E A H K) (h7 : PG G K F C) :
    PG E K G B := by
  have h8 : PR A D B C := h1.2
  have h9 : PR A B C D := h1.1
  have h10 : PR E A H K := h6.1
  have h11 : PR E K A H := h6.2
  have h12 : PR G K F C := h7.1
  have h13 : PR F C G K := «lemma:parallelsymmetric» G K F C h12
  have h14 : PR C F G K := («lemma:parallelflip» F C G K h13).1
  have h15 : PR G C K F := h7.2
  have h16 : PR B C A D := «lemma:parallelsymmetric» A D B C h8
  have h17 : PR C D A B := «lemma:parallelsymmetric» A B C D h9
  have h18 : PR A H E K := «lemma:parallelsymmetric» E K A H h11
  have h19 : TP A B C D := «lemma:paralleldef2B» A B C D h9
  have h20 : TP E A H K := «lemma:paralleldef2B» E A H K h10
  have h21 : TP G C K F := «lemma:paralleldef2B» G C K F h15
  have h22 : TP B C A D := «lemma:paralleldef2B» B C A D h16
  have h23 : SS A D B C := h22.2.2.2
  have h24 : SS A D C B := «lemma:samesideflip» A D B C h23
  have h25 : SS D A C B := («lemma:samesidesymmetric» A D C B h24).1
  have h26 : SS C D A B := h19.2.2.2
  have h27 : SS H K E A := h20.2.2.2
  have h28 : SS K F G C := h21.2.2.2
  have h29 : NE A E := («lemma:betweennotequal» A E B h3).2.1
  have h30 : NE A H := («lemma:betweennotequal» A H D h2).2.1
  have h31 : NE B G := («lemma:betweennotequal» B G C h5).2.1
  have h32 : NE A B := («lemma:betweennotequal» A E B h3).2.2
  have h33 : NE B A := «lemma:inequalitysymmetric» A B h32
  obtain ⟨e, h34⟩ := «lemma:extension» B A B A h33 h33
  have h35 : BE B A e := h34.1
  have h36 : BE e A B := «axiom:betweennesssymmetry» B A e h35
  have h37 : SS D C A B := («lemma:samesidesymmetric» C D A B h26).1
  have h38 : PR A D B C := h8
  have h39 : RT D A B A B C := («proposition:29C» A D B C e h38 h37 h36).2
  have h40 : BE B E A := «axiom:betweennesssymmetry» A E B h3
  have h41 : BE E A e := «lemma:3.6a» B E A e h40 h35
  have h42 : BE e A E := «axiom:betweennesssymmetry» E A e h41
  have h43 : PR A H E K := h18
  have h44 : SS H K A E := («lemma:samesidesymmetric» H K E A h27).2.1
  have h45 : RT H A E A E K := («proposition:29C» A H E K e h43 h44 h42).2
  have h46 : RA A E B := «lemma:ray4» A B E (Or.inr (Or.inr (h3))) h29
  have h47 : RA A H D := «lemma:ray4» A D H (Or.inr (Or.inr (h2))) h30
  have h48 : NC A H E := («lemma:parallelNC» A H E K h43).1
  have h49 : NC E A H := («lemma:NCorder» A H E h48).2.2.1
  have h50 : EA E A H E A H := «lemma:equalanglesreflexive» E A H h49
  have h51 : EA E A H B A D := «lemma:equalangleshelper» E A H E A H B D h50 h46 h47
  have h52 : EA H A E D A B := «lemma:equalanglesflip» E A H B A D h51
  have h53 : EA A E K A B C := («lemma:supplements2» H A E A E K D A B A B C h45 h52 h39).1
  have h54 : SS C D A B := h26
  have h55 : SS C D B A := «lemma:samesideflip» C D A B h54
  have h56 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h57 : CO B A E := («lemma:collinearorder» A E B h56).2.2.1
  have h58 : NE E B := («lemma:betweennotequal» A E B h3).1
  have h59 : NE B E := «lemma:inequalitysymmetric» E B h58
  have h60 : SS C D B E := «lemma:samesidecollinear» C D B A E h55 h57 h59
  have h61 : RA A H D := «lemma:ray4» A D H (Or.inr (Or.inr (h2))) h30
  have h62 : RA A D H := «lemma:ray5» A H D h61
  have h63 : SS C H B E := «lemma:sameside2» C D B E A H h60 h57 h62
  have h64 : SS H K E A := h27
  have h65 : CO E A B := («lemma:collinearorder» A E B h56).1
  have h66 : SS H K E B := «lemma:samesidecollinear» H K E A B h64 h65 h58
  have h67 : SS H K B E := «lemma:samesideflip» H K E B h66
  have h68 : SS C K B E := «lemma:samesidetransitive» C H B E K h63 h67
  have h69 : SS K C B E := («lemma:samesidesymmetric» C K B E h68).1
  have h70 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) h31
  have h71 : RA B C G := «lemma:ray5» B G C h70
  have h72 : B = B := «cn:equalityreflexive» B
  have h73 : CO B B E := Or.inl h72
  have h74 : SS K G B E := «lemma:sameside2» K C B E B G h69 h73 h71
  have h75 : SS K G E B := «lemma:samesideflip» K G B E h74
  have h76 : RA B E A := «lemma:ray4» B A E (Or.inr (Or.inr (h40))) h59
  have h77 : RA B A E := «lemma:ray5» B E A h76
  have h78 : EA A E K E B G := «lemma:equalangleshelper» A E K A B C E G h53 h77 h71
  have h79 : PR E K B G := «proposition:28D» A E B K G h3 h78 h75
  have h80 : PR E K G B := («lemma:parallelflip» E K B G h79).2.1
  have h81 : SS D A C B := h25
  have h82 : NE B C := («lemma:betweennotequal» B G C h5).2.2
  obtain ⟨c, h83⟩ := «lemma:extension» B C B C h82 h82
  have h84 : BE B C c := h83.1
  have h85 : BE c C B := «axiom:betweennesssymmetry» B C c h84
  have h86 : PR C D B A := («lemma:parallelflip» C D A B h17).2.1
  have h87 : RT D C B C B A := («proposition:29C» C D B A c h86 h81 h85).2
  have h88 : PR C F G K := h14
  have h89 : SS K F G C := h28
  have h90 : SS K F C G := «lemma:samesideflip» K F G C h89
  have h91 : SS F K C G := («lemma:samesidesymmetric» K F C G h90).1
  have h92 : BE C G B := «axiom:betweennesssymmetry» B G C h5
  have h93 : BE c C G := «axiom:innertransitivity» c C B G h85 h92
  have h94 : RT F C G C G K := («proposition:29C» C F G K c h88 h91 h93).2
  have h95 : NC D B C := («lemma:parallelNC» A D B C h38).2.2.1
  have h96 : NC D C B := («lemma:NCorder» D B C h95).2.2.2.1
  have h97 : EA D C B D C B := «lemma:equalanglesreflexive» D C B h96
  have h98 : BE C F D := «axiom:betweennesssymmetry» D F C h4
  have h99 : NE C F := («lemma:betweennotequal» C F D h98).2.1
  have h100 : RA C F D := «lemma:ray4» C D F (Or.inr (Or.inr (h98))) h99
  have h101 : RA C D F := «lemma:ray5» C F D h100
  have h102 : BE C G B := «axiom:betweennesssymmetry» B G C h5
  have h103 : NE C G := («lemma:betweennotequal» c C G h93).1
  have h104 : RA C G B := «lemma:ray4» C B G (Or.inr (Or.inr (h102))) h103
  have h105 : RA C B G := «lemma:ray5» C G B h104
  have h106 : EA D C B F C G := «lemma:equalangleshelper» D C B D C B F G h97 h101 h105
  have h107 : EA C B A C G K := («lemma:supplements2» D C B C B A F C G C G K h87 h106 h94).1
  have h108 : EA C G K C B A := «lemma:equalanglessymmetric» C B A C G K h107
  have h109 : A = A := «cn:equalityreflexive» A
  have h110 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h109)) h33
  have h111 : NE B G := («lemma:betweennotequal» B G C h5).2.1
  have h112 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) h111
  have h113 : RA B C G := «lemma:ray5» B G C h112
  have h114 : EA C G K G B A := «lemma:equalangleshelper» C G K C B A G A h108 h113 h110
  have h115 : CO B G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h116 : CO C B G := («lemma:collinearorder» B G C h115).2.2.1
  have h117 : SS A D B C := h23
  have h118 : BE C F D := «axiom:betweennesssymmetry» D F C h4
  have h119 : NE C F := («lemma:betweennotequal» C F D h118).2.1
  have h120 : RA C F D := «lemma:ray4» C D F (Or.inr (Or.inr (h118))) h119
  have h121 : RA C D F := «lemma:ray5» C F D h120
  have h122 : C = C := «cn:equalityreflexive» C
  have h123 : CO B C C := Or.inr (Or.inr (Or.inl h122))
  have h124 : SS A F B C := «lemma:sameside2» A D B C C F h117 h123 h121
  have h125 : PR G C K F := h15
  have h126 : TP G C K F := «lemma:paralleldef2B» G C K F h125
  have h127 : SS K F G C := h126.2.2.2
  have h128 : CO C G B := («lemma:collinearorder» C B G h116).2.2.2.1
  have h129 : NE C B := «lemma:inequalitysymmetric» B C h82
  have h130 : SS K F C G := «lemma:samesideflip» K F G C h127
  have h131 : SS K F C B := «lemma:samesidecollinear» K F C G B h130 h128 h129
  have h132 : SS K F B C := «lemma:samesideflip» K F C B h131
  have h133 : SS F K B C := («lemma:samesidesymmetric» K F B C h132).1
  have h134 : SS A K B C := «lemma:samesidetransitive» A F B C K h124 h133
  have h135 : SS K A B C := («lemma:samesidesymmetric» A K B C h134).1
  have h136 : CO B C G := («lemma:collinearorder» C B G h116).1
  have h137 : NE B G := h31
  have h138 : SS K A B G := «lemma:samesidecollinear» K A B C G h135 h136 h137
  have h139 : SS K A G B := «lemma:samesideflip» K A B G h138
  have h140 : PR G K B A := «proposition:28D» C G B K A h102 h114 h139
  have h141 : PR G K A B := («lemma:parallelflip» G K B A h140).2.1
  have h142 : CO A B E := («lemma:collinearorder» B A E h57).1
  have h143 : PR G K E B := «lemma:collinearparallel» G K A B E h141 h142 h58
  have h144 : PR E B G K := «lemma:parallelsymmetric» G K E B h143
  have h145 : PR E B K G := («lemma:parallelflip» E B G K h144).2.1
  have h146 : PG E K G B := ⟨h80, h145⟩
  exact h146

end Euclid
