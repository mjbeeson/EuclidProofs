import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_sumsofdoubles
import EuclidLean.Prop05
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20A» (A E C B H : 𝕄) (h1 : NE A E) (h2 : EE E A E C) (h3 : EE E A E B) (h4 : NE C B) (h5 : NE A B) (h6 : NC A B C) (h7 : NC E A B) (h8 : NC E A C) (h9 : BE A E H) (h10 : BE B H C) :
    DA B E C B A C := by
  obtain ⟨F, h11⟩ := «lemma:extension» A E A E h1 h1
  have h12 : BE A E F := h11.1
  have h13 : EE E F A E := h11.2
  have h14 : EE A E E F := «lemma:congruencesymmetric» E F A E h13
  have h16 : NC B A E := («lemma:NCorder» E A B h7).2.2.2.2
  have h17 : NC A E B := («lemma:NCorder» E A B h7).1
  have h18 : TR B A E := h16
  have h19 : TR E A B := h7
  have h20 : IS E A B := ⟨h19, h3⟩
  have h21 : EA E A B E B A := «proposition:05» E A B h20
  have h23 : AS E B A B A E B E F := «proposition:32» B A E F h18 h12
  have h24 : EA E B A E A B := «lemma:equalanglessymmetric» E A B E B A h21
  have h25 : EA E A B B A E := «lemma:ABCequalsCBA» E A B h7
  have h26 : EA E B A B A E := «lemma:equalanglestransitive» E B A E A B B A E h24 h25
  have h27 : DA B E F E B A := «lemma:sumofequalsisdouble» E B A B A E B E F h26 h23
  have h30 : NC C A E := («lemma:NCorder» E A C h8).2.2.2.2
  have h31 : NC A E C := («lemma:NCorder» E A C h8).1
  have h32 : TR C A E := h30
  have h33 : TR E A C := h8
  have h34 : IS E A C := ⟨h33, h2⟩
  have h35 : EA E A C E C A := «proposition:05» E A C h34
  have h36 : AS E C A C A E C E F := «proposition:32» C A E F h32 h12
  have h37 : EA E C A E A C := «lemma:equalanglessymmetric» E A C E C A h35
  have h38 : EA E A C C A E := «lemma:ABCequalsCBA» E A C h8
  have h39 : EA E C A C A E := «lemma:equalanglestransitive» E C A E A C C A E h37 h38
  have h40 : DA C E F E C A := «lemma:sumofequalsisdouble» E C A C A E C E F h39 h36
  have h44 : B = B := «cn:equalityreflexive» B
  have h45 : NE E B := («lemma:NCdistinct» A E B h17).2.1
  have h46 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h44)) h45
  have h47 : C = C := «cn:equalityreflexive» C
  have h48 : NE E C := («lemma:NCdistinct» A E C h31).2.1
  have h49 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h47)) h48
  have h50 : BE A E H := h9
  have h51 : BE A E F := h11.1
  have h52 : RA E F H := ⟨A, h50, h51⟩
  have h53 : NC B E F := «lemma:anglesumNC» E B A B A E B E F h23
  have h54 : EA B E F B E F := «lemma:equalanglesreflexive» B E F h53
  have h55 : EA B E F B E H := «lemma:equalangleshelper» B E F B E F B H h54 h46 h52
  have h56 : NC C E F := «lemma:anglesumNC» E C A C A E C E F h36
  have h57 : NC F E C := («lemma:NCorder» C E F h56).2.2.2.2
  have h58 : EA F E C F E C := «lemma:equalanglesreflexive» F E C h57
  have h59 : EA F E C H E C := «lemma:equalangleshelper» F E C F E C H C h58 h52 h49
  have h60 : EA H E C F E C := «lemma:equalanglessymmetric» F E C H E C h59
  have h61 : BE B H C := h10
  have h62 : AS B E F F E C B E C := ⟨H, h55, h59, h61⟩
  have h64 : AS E B A B A E B E F := h23
  have h65 : EA B E F F E B := «lemma:ABCequalsCBA» B E F h53
  have h66 : AS E B A B A E F E B := «lemma:angleaddition2» E B A B A E B E F F E B h64 h65
  have h67 : EA E B A E A B := «lemma:equalanglessymmetric» E A B E B A h21
  have h68 : EA E A B B A E := «lemma:ABCequalsCBA» E A B h7
  have h69 : EA E B A B A E := «lemma:equalanglestransitive» E B A E A B B A E h67 h68
  have h70 : EA E A B E B A := h21
  have h71 : NC F E B := («lemma:NCorder» B E F h53).2.2.2.2
  have h72 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h51))))
  have h73 : CO F E A := («lemma:collinearorder» A E F h72).2.2.2.2
  have h74 : F = F := «cn:equalityreflexive» F
  have h75 : CO F E F := Or.inr (Or.inl h74)
  have h76 : NE A F := («lemma:betweennotequal» A E F h51).2.2
  have h77 : NE F A := «lemma:inequalitysymmetric» A F h76
  have h78 : NC F A B := «lemma:NChelper» F E B F A h71 h75 h73 h77
  have h79 : EA F A B F A B := «lemma:equalanglesreflexive» F A B h78
  have h80 : NE A E := («lemma:betweennotequal» A E F h51).2.1
  have h81 : RA A F E := «lemma:ray4» A E F (Or.inl h51) h76
  have h82 : B = B := «cn:equalityreflexive» B
  have h83 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h82)) h5
  have h84 : EA F A B E A B := «lemma:equalangleshelper» F A B F A B E B h79 h81 h83
  have h85 : EA F A B B A E := «lemma:equalanglestransitive» F A B E A B B A E h84 h68
  have h86 : EA B A E F A B := «lemma:equalanglessymmetric» F A B B A E h85
  have h87 : NC E B A := («lemma:NCorder» A E B h17).2.1
  have h88 : EA E B A E B A := «lemma:equalanglesreflexive» E B A h87
  have h89 : AS E B A B A E B E F := h23
  have h90 : AS E B A F A B B E F := «lemma:anglesumrespectscongruence» E B A B A E B E F E B A F A B h89 h88 h86
  have h91 : NC B E F := («lemma:NCorder» F E B h71).2.2.2.2
  have h92 : EA B E F F E B := «lemma:ABCequalsCBA» B E F h91
  have h93 : AS E B A F A B F E B := «lemma:angleaddition2» E B A F A B B E F F E B h90 h92
  have h94 : AS F A B E B A F E B := («lemma:anglesumcommutative» E B A F A B B E F h90).1
  have h95 : EA E A B E B A := h21
  have h96 : EA F A B B A E := h85
  have h97 : NC B A E := («lemma:NCorder» E B A h87).2.1
  have h98 : EA B A E E A B := «lemma:ABCequalsCBA» B A E h97
  have h99 : EA F A B E B A := «lemma:equalanglestransitive» F A B E A B E B A h84 h95
  have h100 : DA F E B F A B := «lemma:sumofequalsisdouble» F A B E B A F E B h99 h94
  have h102 : NC F A C := «lemma:NChelper» F E C F A h57 h75 h73 h77
  have h103 : EA F A C F A C := «lemma:equalanglesreflexive» F A C h102
  have h104 : C = C := «cn:equalityreflexive» C
  have h105 : NE A C := («lemma:NCdistinct» F A C h102).2.1
  have h106 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl h104)) h105
  have h107 : EA F A C E A C := «lemma:equalangleshelper» F A C F A C E C h103 h81 h106
  have h108 : EA F A C C A E := «lemma:equalanglestransitive» F A C E A C C A E h107 h38
  have h109 : EA C A E F A C := «lemma:equalanglessymmetric» F A C C A E h108
  have h110 : NC E C A := («lemma:NCorder» A E C h31).2.1
  have h111 : EA E C A E C A := «lemma:equalanglesreflexive» E C A h110
  have h112 : AS E C A C A E C E F := h36
  have h113 : AS E C A F A C C E F := «lemma:anglesumrespectscongruence» E C A C A E C E F E C A F A C h112 h111 h109
  have h114 : NC C E F := («lemma:NCorder» F E C h57).2.2.2.2
  have h115 : EA C E F F E C := «lemma:ABCequalsCBA» C E F h114
  have h116 : AS E C A F A C F E C := «lemma:angleaddition2» E C A F A C C E F F E C h113 h115
  have h117 : AS F A C E C A F E C := («lemma:anglesumcommutative» E C A F A C C E F h113).1
  have h118 : EA E A C E C A := h35
  have h119 : EA F A C C A E := h108
  have h120 : NC C A E := («lemma:NCorder» E C A h110).2.1
  have h121 : EA C A E E A C := «lemma:ABCequalsCBA» C A E h120
  have h122 : EA F A C E C A := «lemma:equalanglestransitive» F A C E A C E C A h107 h118
  have h123 : DA F E C F A C := «lemma:sumofequalsisdouble» F A C E C A F E C h122 h117
  have h125 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h82)) h5
  have h126 : NE A H := («lemma:betweennotequal» A E H h50).2.2
  have h127 : NE E F := («lemma:NCdistinct» C E F h114).2.1
  have h128 : NE A E := («lemma:betweennotequal» A E F h51).2.1
  have h129 : RA A E H := «lemma:ray4» A H E (Or.inr (Or.inr (h50))) h128
  have h130 : NE A E := («lemma:betweennotequal» A E F h51).2.1
  have h131 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h51))) h130
  have h132 : RA A F H := «lemma:ray3» A E F H h131 h129
  have h133 : NC C A F := («lemma:NCorder» F A C h102).2.2.2.2
  have h134 : EA C A F C A F := «lemma:equalanglesreflexive» C A F h133
  have h135 : EA C A F C A H := «lemma:equalangleshelper» C A F C A F C H h134 h106 h132
  have h136 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl h104)) h105
  have h137 : EA F A C H A C := «lemma:equalangleshelper» F A C E A C H C h107 h129 h136
  have h138 : BE B H C := h10
  have h139 : RA A B B := h83
  have h140 : RA A H F := «lemma:ray5» A F H h132
  have h141 : NC B A F := («lemma:NCorder» F A B h78).2.2.2.2
  have h142 : EA B A F B A F := «lemma:equalanglesreflexive» B A F h141
  have h143 : EA B A F B A H := «lemma:equalangleshelper» B A F B A F B H h142 h139 h132
  have h144 : AS B A F F A C B A C := ⟨H, h143, h137, h138⟩
  have h146 : DA B E C B A C := «lemma:sumsofdoubles» F E B A C H h100 h123 h62 h144 h50 h138 h51
  exact h146

end Euclid
