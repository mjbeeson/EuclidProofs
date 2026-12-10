import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_9_5
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_righttogether
import EuclidLean.L_supplements
import EuclidLean.Prop01
import EuclidLean.Prop04
import EuclidLean.Prop08
import EuclidLean.Prop10
import EuclidLean.Prop15
import EuclidLean.Prop23B
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.15» (J G P Q A : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) :
    ∃ B C D E F, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (ON F J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E F) ∧ (EE E F F A) ∧ (EA F A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E F) ∧ (EA D E F E F A) ∧ (BE A G D) ∧ (BE B G E) ∧ (BE C G F) := by
  have h3 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h4 : NE A G := «lemma:inequalitysymmetric» G A h3
  have h5 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G A P Q h3 h5
  obtain ⟨D, h7⟩ := «lemma:extension» A G G A h4 h3
  have h8 : BE A G D := h7.1
  have h9 : EE G D G A := h7.2
  have h10 : NE G D := («lemma:betweennotequal» A G D h8).1
  obtain ⟨C, h11⟩ := «proposition:01» G D h10
  have h12 : EL G D C := h11.1
  have h13 : TR G D C := h11.2
  have h14 : (EE G D D C) ∧ (EE D C C G) := h12
  have h15 : EE G D D C := h14.1
  have h16 : EE D C C G := h14.2
  have h17 : NC G D C := h13
  have h18 : NC D G C := («lemma:NCorder» G D C h17).1
  have h19 : NC C G D := («lemma:NCorder» G D C h17).2.2.1
  have h20 : NC G C D := («lemma:NCorder» C G D h19).1
  have h21 : NC C D G := («lemma:NCorder» G C D h20).2.1
  have h22 : NE G C := («lemma:NCdistinct» G C D h20).1
  obtain ⟨L, K, h23⟩ := «proposition:23B» G D D G C C h10 h18 h17
  have h24 : RA G D K := h23.1
  have h25 : EA L G K D G C := h23.2.1
  have h26 : OS L G D C := h23.2.2
  have h27 : NE L G := («lemma:angledistinct» L G K D G C h25).1
  have h28 : NE G L := «lemma:inequalitysymmetric» L G h27
  obtain ⟨E, h29⟩ := «lemma:layoff» G L G C h28 h22
  have h30 : RA G L E := h29.1
  have h31 : EE G E G C := h29.2
  have h32 : RA G K D := «lemma:ray5» G D K h24
  have h33 : EA D G C L G K := «lemma:equalanglessymmetric» L G K D G C h25
  have h34 : EA D G C E G D := «lemma:equalangleshelper» D G C L G K E D h33 h30 h32
  have h35 : EA E G D D G C := «lemma:equalanglessymmetric» D G C E G D h34
  have h36 : RA G E L := «lemma:ray5» G L E h30
  have h37 : G = G := «cn:equalityreflexive» G
  have h38 : CO G D G := Or.inr (Or.inl h37)
  have h39 : OS E G D C := «lemma:9.5» L G D C G E h26 h36 h38
  have h40 : NC E G D := «lemma:equalanglesNC» D G C E G D h34
  have h41 : NC G D E := («lemma:NCorder» E G D h40).2.1
  have h42 : NC G E D := («lemma:NCorder» E G D h40).1
  have h43 : EA D G C C G D := «lemma:ABCequalsCBA» D G C h18
  have h44 : EA E G D C G D := «lemma:equalanglestransitive» E G D D G C C G D h35 h43
  have h45 : EE G D G D := «cn:congruencereflexive» G D
  have h46 : (EE E D C D) ∧ (EA G E D G C D) ∧ (EA G D E G D C) := «proposition:04» G E G C D D h31 h45 h44
  have h47 : EE E D C D := h46.1
  obtain ⟨M, h48⟩ := «proposition:10» G D h10
  have h49 : BE G M D := h48.1
  have h50 : EE M G M D := h48.2
  have h51 : EE G M D M := («lemma:congruenceflip» M G M D h50).1
  have h52 : EE C G D C := «lemma:congruencesymmetric» D C C G h16
  have h53 : EE G C D C := («lemma:congruenceflip» C G D C h52).2.1
  have h54 : CO G M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h49))))
  have h55 : CO G D M := («lemma:collinearorder» G M D h54).2.2.2.1
  have h56 : NE G M := («lemma:betweennotequal» G M D h49).2.1
  have h57 : NC G M C := «lemma:NChelper» G D C G M h17 h38 h55 h56
  have h58 : NE M C := («lemma:NCdistinct» G M C h57).2.1
  have h59 : RR G M C := ⟨D, h49, h51, h53, h58⟩
  have h60 : EE G E D C := «lemma:congruencetransitive» G E G C D C h31 h53
  have h61 : EE C D E D := «lemma:congruencesymmetric» E D C D h47
  have h62 : EE D C D E := («lemma:congruenceflip» C D E D h61).1
  have h63 : EE G E D E := «lemma:congruencetransitive» G E D C D E h60 h62
  have h64 : NC G M E := «lemma:NChelper» G D E G M h41 h38 h55 h56
  have h65 : NE M E := («lemma:NCdistinct» G M E h64).2.1
  have h66 : RR G M E := ⟨D, h49, h51, h63, h65⟩
  have h67 : RR C M G := «lemma:8.2» G M C h59
  have h68 : OS C G D E := «lemma:oppositesidesymmetric» E G D C h39
  obtain ⟨R, h69⟩ := id h68
  have h70 : BE C R E := h69.1
  have h71 : CO G D R := h69.2.1
  have h72 : CO G M R := «lemma:collinear5» G D G M R h10 h38 h55 h71
  have h73 : OS C G M E := ⟨R, h70, h72, h57⟩
  have h74 : (RT C M G G M E) ∧ (BE C M E) := «lemma:righttogether» C M G E h67 h66 h73
  have h75 : BE C M E := h74.2
  have h76 : NC E G D := h40
  have h77 : EA E G D E G D := «lemma:equalanglesreflexive» E G D h76
  have h78 : NE G E := («lemma:NCdistinct» G E D h42).1
  have h79 : E = E := «cn:equalityreflexive» E
  have h80 : (BE G E E) ∨ (E = E) ∨ (BE G E E) := Or.inr (Or.inl h79)
  have h81 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl h79)) h78
  have h82 : (BE G M D) ∨ (M = D) ∨ (BE G D M) := Or.inl h49
  have h83 : RA G D M := «lemma:ray4» G M D (Or.inl h49) h10
  have h84 : EA E G D E G M := «lemma:equalangleshelper» E G D E G D E M h77 h81 h83
  have h85 : EA D G C D G C := «lemma:equalanglesreflexive» D G C h18
  have h86 : C = C := «cn:equalityreflexive» C
  have h87 : (BE G C C) ∨ (C = C) ∨ (BE G C C) := Or.inr (Or.inl h86)
  have h88 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl h86)) h22
  have h89 : EA D G C M G C := «lemma:equalangleshelper» D G C D G C M C h85 h83 h88
  have h90 : BE E M C := «axiom:betweennesssymmetry» C M E h75
  have h91 : AS E G D D G C E G C := ⟨M, h84, h89, h90⟩
  have h92 : TR C D G := h21
  have h93 : BE D G A := «axiom:betweennesssymmetry» A G D h8
  have h94 : AS G C D C D G C G A := «proposition:32» C D G A h92 h93
  have h95 : EE D C G D := «lemma:congruencesymmetric» G D D C h15
  have h96 : EE C D D G := («lemma:congruenceflip» D C G D h95).1
  have h97 : EE D C D G := («lemma:congruenceflip» C D D G h96).2.1
  have h98 : EE G C D G := «lemma:congruencetransitive» G C D C D G h53 h97
  have h99 : NC D C G := («lemma:NCorder» C D G h21).1
  have h100 : TR D C G := h99
  have h101 : (EA D G C C D G) ∧ (EA C D G G C D) ∧ (EA G C D D G C) := «proposition:08» G D C D C G h13 h100 h15 h98 h16
  have h102 : EA D G C C D G := h101.1
  have h103 : EA C D G G C D := h101.2.1
  have h104 : EA G C D D G C := h101.2.2
  have h105 : EA G C D E G D := «lemma:equalanglestransitive» G C D D G C E G D h104 h34
  have h106 : EA C D G D G C := «lemma:equalanglessymmetric» D G C C D G h102
  have h107 : EA C G A E G C := «lemma:angleaddition» G C D C D G C G A E G D D G C E G C h94 h105 h106 h91
  have h108 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h109 : CO G D A := («lemma:collinearorder» A G D h108).2.1
  have h110 : NC G A C := «lemma:NChelper» G D C G A h17 h38 h109 h3
  have h111 : NC C G A := («lemma:NCorder» G A C h110).2.2.1
  have h112 : EA E G C C G A := «lemma:equalanglessymmetric» C G A E G C h107
  have h113 : EA C G A A G C := «lemma:ABCequalsCBA» C G A h111
  have h114 : EA E G C A G C := «lemma:equalanglestransitive» E G C C G A A G C h112 h113
  have h115 : NE C G := «lemma:inequalitysymmetric» G C h22
  obtain ⟨F, h116⟩ := «lemma:extension» C G G C h115 h22
  have h117 : BE C G F := h116.1
  have h118 : EE G F G C := h116.2
  have h119 : NE E G := «lemma:inequalitysymmetric» G E h78
  obtain ⟨B, h120⟩ := «lemma:extension» E G G E h119 h78
  have h121 : BE E G B := h120.1
  have h122 : EE G B G E := h120.2
  have h123 : SU E G C C B := ⟨h88, h121⟩
  have h124 : SU A G C C D := ⟨h88, h8⟩
  have h125 : EA C G B C G D := «lemma:supplements» E G C A G C C B C D h114 h123 h124
  have h126 : EE G C G D := «lemma:congruencetransitive» G C D C G D h53 h95
  have h127 : EE G C G A := «lemma:congruencetransitive» G C G D G A h126 h9
  have h128 : EE G E G A := «lemma:congruencetransitive» G E G C G A h31 h127
  have h129 : EE G B G A := «lemma:congruencetransitive» G B G E G A h122 h128
  have h130 : EE G F G A := «lemma:congruencetransitive» G F G C G A h118 h127
  have h131 : EE G A G A := «cn:congruencereflexive» G A
  have h132 : BE B G E := «axiom:betweennesssymmetry» E G B h121
  have h133 : BE F G C := «axiom:betweennesssymmetry» C G F h117
  have h134 : CO E G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h121))))
  have h135 : CO G E B := («lemma:collinearorder» E G B h134).1
  have h136 : CO G B E := («lemma:collinearorder» E G B h134).2.1
  have h137 : CO C G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h117))))
  have h138 : CO G C F := («lemma:collinearorder» C G F h137).1
  have h139 : CO G E G := Or.inr (Or.inl h37)
  have h140 : CO G B G := Or.inr (Or.inl h37)
  have h141 : CO G C G := Or.inr (Or.inl h37)
  have h142 : NE G B := («lemma:betweennotequal» E G B h121).1
  have h143 : NE G F := («lemma:betweennotequal» C G F h117).1
  have h144 : NC G B D := «lemma:NChelper» G E D G B h42 h139 h135 h142
  have h145 : NC G D B := («lemma:NCorder» G B D h144).2.2.2.1
  have h146 : NC G A B := «lemma:NChelper» G D B G A h145 h38 h109 h3
  have h147 : NC A G B := («lemma:NCorder» G A B h146).1
  have h148 : EA D G E D G C := «lemma:equalanglesflip» E G D C G D h44
  have h149 : EA D G E C G D := «lemma:equalanglestransitive» D G E D G C C G D h148 h43
  have h150 : (EA A G B E G D) ∧ (EA B G D A G E) := «proposition:15» A G D B E h8 h132 h147
  have h151 : EA A G B E G D := h150.1
  have h152 : EA A G B C G D := «lemma:equalanglestransitive» A G B E G D C G D h151 h44
  have h153 : NC G F D := «lemma:NChelper» G C D G F h20 h141 h138 h143
  have h154 : NC G D F := («lemma:NCorder» G F D h153).2.2.2.1
  have h155 : NC G A F := «lemma:NChelper» G D F G A h154 h38 h109 h3
  have h156 : NC A G F := («lemma:NCorder» G A F h155).1
  have h157 : (EA A G F C G D) ∧ (EA F G D A G C) := «proposition:15» A G D F C h8 h133 h156
  have h158 : EA A G F C G D := h157.1
  have h159 : EA F G A D G C := «lemma:equalanglesflip» A G F C G D h158
  have h160 : EA F G A C G D := «lemma:equalanglestransitive» F G A D G C C G D h159 h43
  have h161 : EA B G C D G C := «lemma:equalanglesflip» C G B C G D h125
  have h162 : EA B G C C G D := «lemma:equalanglestransitive» B G C D G C C G D h161 h43
  have h163 : EA C G D C G B := «lemma:equalanglessymmetric» C G B C G D h125
  have h164 : NC C G B := «lemma:equalanglesNC» C G D C G B h163
  have h165 : NC G B C := («lemma:NCorder» C G B h164).2.1
  have h166 : NC G E C := «lemma:NChelper» G B C G E h165 h140 h136 h78
  have h167 : NC G C E := («lemma:NCorder» G E C h166).2.2.2.1
  have h168 : NC G F E := «lemma:NChelper» G C E G F h167 h141 h138 h143
  have h169 : NC E G F := («lemma:NCorder» G F E h168).2.2.1
  have h170 : (EA E G F C G B) ∧ (EA F G B E G C) := «proposition:15» E G B F C h121 h133 h169
  have h171 : EA E G F C G B := h170.1
  have h172 : EA E G F C G D := «lemma:equalanglestransitive» E G F C G B C G D h171 h125
  have h173 : EA C G D C G D := «lemma:equalanglesreflexive» C G D h19
  have h174 : EE G B P Q := «lemma:congruencetransitive» G B G A P Q h129 h5
  have h175 : ON B J := ⟨P, Q, G, h1, h174, h6⟩
  have h176 : EE G C P Q := «lemma:congruencetransitive» G C G A P Q h127 h5
  have h177 : ON C J := ⟨P, Q, G, h1, h176, h6⟩
  have h178 : EE G D P Q := «lemma:congruencetransitive» G D G A P Q h9 h5
  have h179 : ON D J := ⟨P, Q, G, h1, h178, h6⟩
  have h180 : EE G E P Q := «lemma:congruencetransitive» G E G A P Q h128 h5
  have h181 : ON E J := ⟨P, Q, G, h1, h180, h6⟩
  have h182 : EE G F P Q := «lemma:congruencetransitive» G F G A P Q h130 h5
  have h183 : ON F J := ⟨P, Q, G, h1, h182, h6⟩
  have h184 : EE G A G B := «lemma:congruencesymmetric» G B G A h129
  have h185 : EE G A G C := «lemma:congruencesymmetric» G C G A h127
  have h186 : EE G A G D := «lemma:congruencesymmetric» G D G A h9
  have h187 : EE G A G E := «lemma:congruencesymmetric» G E G A h128
  have h188 : EE G A G F := «lemma:congruencesymmetric» G F G A h130
  have h189 : EE G B G C := «lemma:congruencetransitive» G B G A G C h129 h185
  have h190 : EE G B G D := «lemma:congruencetransitive» G B G C G D h189 h126
  have h191 : EE G B G E := «lemma:congruencetransitive» G B G A G E h129 h187
  have h192 : EE G B G F := «lemma:congruencetransitive» G B G A G F h129 h188
  have h193 : EE G C G B := «lemma:congruencetransitive» G C G A G B h127 h184
  have h194 : EE G C G D := «lemma:congruencetransitive» G C G B G D h193 h190
  have h195 : EE G C G E := «lemma:congruencetransitive» G C G B G E h193 h191
  have h196 : EE G C G F := «lemma:congruencetransitive» G C G B G F h193 h192
  have h197 : EE G D G B := «lemma:congruencetransitive» G D G A G B h9 h184
  have h198 : EE G D G C := «lemma:congruencetransitive» G D G B G C h197 h189
  have h199 : EE G D G E := «lemma:congruencetransitive» G D G C G E h198 h195
  have h200 : EE G D G F := «lemma:congruencetransitive» G D G C G F h198 h196
  have h201 : EE G E G B := «lemma:congruencetransitive» G E G A G B h128 h184
  have h202 : EE G E G C := «lemma:congruencetransitive» G E G B G C h201 h189
  have h203 : EE G E G D := «lemma:congruencetransitive» G E G C G D h202 h194
  have h204 : EE G E G F := «lemma:congruencetransitive» G E G D G F h203 h200
  have h205 : EE G F G B := «lemma:congruencetransitive» G F G A G B h130 h184
  have h206 : EE G F G C := «lemma:congruencetransitive» G F G B G C h205 h189
  have h207 : EE G F G D := «lemma:congruencetransitive» G F G C G D h206 h194
  have h208 : EE G F G E := «lemma:congruencetransitive» G F G D G E h207 h199
  have h209 : EE G C G C := «cn:congruencereflexive» G C
  have h210 : EA C G D A G B := «lemma:equalanglessymmetric» A G B C G D h152
  have h211 : NC A G B := «lemma:equalanglesNC» C G D A G B h210
  have h212 : (EE A B C D) ∧ (EA G A B G C D) ∧ (EA G B A G D C) := «proposition:04» G A G C B D h185 h190 h152
  have h213 : EE A B C D := h212.1
  have h214 : EA C G D B G C := «lemma:equalanglessymmetric» B G C C G D h162
  have h215 : NC B G C := «lemma:equalanglesNC» C G D B G C h214
  have h216 : (EE B C C D) ∧ (EA G B C G C D) ∧ (EA G C B G D C) := «proposition:04» G B G C C D h189 h194 h162
  have h217 : EE B C C D := h216.1
  have h218 : NC C G D := «lemma:equalanglesNC» C G D C G D h173
  have h219 : (EE C D C D) ∧ (EA G C D G C D) ∧ (EA G D C G D C) := «proposition:04» G C G C D D h209 h45 h173
  have h220 : EE C D C D := h219.1
  have h221 : EA C G D D G E := «lemma:equalanglessymmetric» D G E C G D h149
  have h222 : NC D G E := «lemma:equalanglesNC» C G D D G E h221
  have h223 : (EE D E C D) ∧ (EA G D E G C D) ∧ (EA G E D G D C) := «proposition:04» G D G C E D h198 h203 h149
  have h224 : EE D E C D := h223.1
  have h225 : EA C G D E G F := «lemma:equalanglessymmetric» E G F C G D h172
  have h226 : NC E G F := «lemma:equalanglesNC» C G D E G F h225
  have h227 : (EE E F C D) ∧ (EA G E F G C D) ∧ (EA G F E G D C) := «proposition:04» G E G C F D h202 h207 h172
  have h228 : EE E F C D := h227.1
  have h229 : EA C G D F G A := «lemma:equalanglessymmetric» F G A C G D h160
  have h230 : NC F G A := «lemma:equalanglesNC» C G D F G A h229
  have h231 : (EE F A C D) ∧ (EA G F A G C D) ∧ (EA G A F G D C) := «proposition:04» G F G C A D h206 h186 h160
  have h232 : EE F A C D := h231.1
  have h233 : EE C D B C := «lemma:congruencesymmetric» B C C D h217
  have h234 : EE A B B C := «lemma:congruencetransitive» A B C D B C h213 h233
  have h235 : EE C D C D := «lemma:congruencesymmetric» C D C D h220
  have h236 : EE B C C D := «lemma:congruencetransitive» B C C D C D h217 h235
  have h237 : EE C D D E := «lemma:congruencesymmetric» D E C D h224
  have h238 : EE C D D E := «lemma:congruencetransitive» C D C D D E h235 h237
  have h239 : EE C D E F := «lemma:congruencesymmetric» E F C D h228
  have h240 : EE D E E F := «lemma:congruencetransitive» D E C D E F h224 h239
  have h241 : EE C D F A := «lemma:congruencesymmetric» F A C D h232
  have h242 : EE E F F A := «lemma:congruencetransitive» E F C D F A h228 h241
  have h243 : EE C D A B := «lemma:congruencesymmetric» A B C D h213
  have h244 : EE F A A B := «lemma:congruencetransitive» F A C D A B h232 h243
  have h245 : EA F G A C G D := h160
  have h246 : EA C G D D G C := «lemma:ABCequalsCBA» C G D h218
  have h247 : EA C G B D G C := «lemma:equalanglesflip» B G C C G D h162
  have h248 : EA D G C C G B := «lemma:equalanglessymmetric» C G B D G C h247
  have h249 : EA F G A D G C := «lemma:equalanglestransitive» F G A C G D D G C h245 h246
  have h250 : EA F G A C G B := «lemma:equalanglestransitive» F G A D G C C G B h249 h248
  have h251 : A = A := «cn:equalityreflexive» A
  have h252 : B = B := «cn:equalityreflexive» B
  have h253 : NE G A := («lemma:NCdistinct» G A F h155).1
  have h254 : NE G B := («lemma:NCdistinct» G B C h165).1
  have h255 : (BE G A A) ∨ (A = A) ∨ (BE G A A) := Or.inr (Or.inl h251)
  have h256 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl h251)) h253
  have h257 : (BE G B B) ∨ (B = B) ∨ (BE G B B) := Or.inr (Or.inl h252)
  have h258 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl h252)) h254
  have h259 : BE F G C := h133
  have h260 : BE C G F := h116.1
  have h261 : SU F G A A C := ⟨h256, h259⟩
  have h262 : SU C G B B F := ⟨h258, h260⟩
  have h263 : EA A G C B G F := «lemma:supplements» F G A C G B A C B F h250 h261 h262
  have h264 : (EE A C B F) ∧ (EA G A C G B F) ∧ (EA G C A G F B) := «proposition:04» G A G B C F h184 h196 h263
  have h265 : EE A C B F := h264.1
  have h266 : EE B F A C := «lemma:congruencesymmetric» A C B F h265
  have h267 : EE F B A C := («lemma:congruenceflip» B F A C h266).2.1
  have h268 : EE F A A B := h244
  have h269 : EE A F B A := («lemma:congruenceflip» F A A B h268).1
  have h270 : EE A B B C := h234
  have h271 : CO F G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h259))))
  have h272 : CO G C F := («lemma:collinearorder» C G F h137).1
  have h273 : CO G C G := Or.inr (Or.inl h37)
  have h274 : CO G F C := («lemma:collinearorder» F G C h271).1
  have h275 : CO G F G := Or.inr (Or.inl h37)
  have h276 : NC G C B := («lemma:NCorder» C G B h164).1
  have h277 : NE G F := («lemma:betweennotequal» C G F h260).1
  have h278 : NE G C := («lemma:betweennotequal» F G C h259).1
  have h279 : NC G F B := «lemma:NChelper» G C B G F h276 h273 h272 h277
  have h280 : NC G F A := («lemma:NCorder» F G A h230).1
  have h281 : NC G C A := «lemma:NChelper» G F A G C h280 h275 h274 h278
  have h282 : NE F B := («lemma:NCdistinct» G F B h279).2.1
  have h283 : NE A C := («lemma:NCdistinct» G A C h110).2.1
  have h284 : NE A F := («lemma:NCdistinct» G A F h155).2.1
  have h285 : NE A B := («lemma:NCdistinct» G A B h146).2.1
  have h286 : NE B C := («lemma:NCdistinct» G B C h165).2.1
  have h287 : NE B A := «lemma:inequalitysymmetric» A B h285
  have h288 : NE A G := «lemma:inequalitysymmetric» G A h253
  have h289 : NE B G := «lemma:inequalitysymmetric» G B h254
  have h290 : EE G A G F := h188
  have h291 : EE G A G B := h184
  have h292 : EE G B G A := h129
  have h293 : EE G B G C := h189
  have h294 : NC A F B := «lemma:circleNC» G A F B h290 h291 h288 h284 h285 h282
  have h295 : NC B A C := «lemma:circleNC» G B A C h292 h293 h289 h287 h286 h283
  have h296 : TR A F B := h294
  have h297 : TR B A C := h295
  have h298 : (EA F A B A B C) ∧ (EA B F A C A B) ∧ (EA A B F B C A) := «proposition:08» A F B B A C h296 h297 h269 h270 h267
  have h299 : EA F A B A B C := h298.1
  have h300 : EA A G B C G D := h152
  have h301 : EA C G D D G C := «lemma:ABCequalsCBA» C G D h218
  have h302 : EA D G C D G C := «lemma:equalanglesflip» C G D C G D h173
  have h303 : EA D G C D G C := «lemma:equalanglessymmetric» D G C D G C h302
  have h304 : EA A G B D G C := «lemma:equalanglestransitive» A G B C G D D G C h300 h301
  have h305 : EA A G B D G C := «lemma:equalanglestransitive» A G B D G C D G C h304 h303
  have h306 : B = B := «cn:equalityreflexive» B
  have h307 : C = C := «cn:equalityreflexive» C
  have h308 : NE G B := («lemma:NCdistinct» G B C h165).1
  have h309 : NE G C := («lemma:NCdistinct» G C A h281).1
  have h310 : (BE G B B) ∨ (B = B) ∨ (BE G B B) := h257
  have h311 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl h306)) h308
  have h312 : (BE G C C) ∨ (C = C) ∨ (BE G C C) := h87
  have h313 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl h307)) h309
  have h314 : BE A G D := h7.1
  have h315 : BE D G A := h93
  have h316 : SU A G B B D := ⟨h311, h314⟩
  have h317 : SU D G C C A := ⟨h313, h315⟩
  have h318 : EA B G D C G A := «lemma:supplements» A G B D G C B D C A h305 h316 h317
  have h319 : (EE B D C A) ∧ (EA G B D G C A) ∧ (EA G D B G A C) := «proposition:04» G B G C D A h293 h9 h318
  have h320 : EE B D C A := h319.1
  have h321 : EE C A B D := «lemma:congruencesymmetric» B D C A h320
  have h322 : EE A C B D := («lemma:congruenceflip» C A B D h321).2.1
  have h323 : EE A B B C := h234
  have h324 : EE B A C B := («lemma:congruenceflip» A B B C h323).1
  have h325 : EE B C C D := h216.1
  have h326 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h314))))
  have h327 : CO G D A := («lemma:collinearorder» A G D h326).2.1
  have h328 : CO G D G := Or.inr (Or.inl h37)
  have h329 : CO G A D := («lemma:collinearorder» A G D h326).1
  have h330 : CO G A G := Or.inr (Or.inl h37)
  have h331 : NC G D C := («lemma:NCorder» D G C h18).1
  have h332 : NE G A := («lemma:betweennotequal» D G A h315).1
  have h333 : NE G D := («lemma:betweennotequal» A G D h314).1
  have h334 : NC G A C := «lemma:NChelper» G D C G A h331 h328 h327 h332
  have h335 : NC G A B := («lemma:NCorder» A G B h211).1
  have h336 : NC G D B := «lemma:NChelper» G A B G D h335 h330 h329 h333
  have h337 : NE A C := («lemma:NCdistinct» G A C h334).2.1
  have h338 : NE B D := («lemma:NCdistinct» G B D h144).2.1
  have h339 : NE B A := («lemma:NCdistinct» B A C h295).1
  have h340 : NE B C := («lemma:NCdistinct» G B C h165).2.1
  have h341 : NE C D := («lemma:NCdistinct» C D G h21).1
  have h342 : NE C B := «lemma:inequalitysymmetric» B C h340
  have h343 : NE B G := «lemma:inequalitysymmetric» G B h308
  have h344 : NE C G := «lemma:inequalitysymmetric» G C h309
  have h345 : EE G B G A := h129
  have h346 : EE G B G C := h189
  have h347 : EE G C G B := h193
  have h348 : EE G C G D := h126
  have h349 : NC B A C := «lemma:circleNC» G B A C h345 h346 h343 h339 h340 h337
  have h350 : NC C B D := «lemma:circleNC» G C B D h347 h348 h344 h342 h341 h338
  have h351 : TR B A C := h349
  have h352 : TR C B D := h350
  have h353 : (EA A B C B C D) ∧ (EA C A B D B C) ∧ (EA B C A C D B) := «proposition:08» B A C C B D h351 h352 h324 h325 h322
  have h354 : EA A B C B C D := h353.1
  have h355 : EA B G C C G D := h162
  have h356 : EA C G D D G C := «lemma:ABCequalsCBA» C G D h218
  have h357 : EA E G D D G C := «lemma:equalanglesflip» D G E C G D h149
  have h358 : EA D G C E G D := «lemma:equalanglessymmetric» E G D D G C h357
  have h359 : EA B G C D G C := «lemma:equalanglestransitive» B G C C G D D G C h355 h356
  have h360 : EA B G C E G D := «lemma:equalanglestransitive» B G C D G C E G D h359 h358
  have h361 : C = C := «cn:equalityreflexive» C
  have h362 : D = D := «cn:equalityreflexive» D
  have h363 : NE G C := («lemma:NCdistinct» G C A h281).1
  have h364 : NE G D := («lemma:NCdistinct» G D B h336).1
  have h365 : (BE G C C) ∨ (C = C) ∨ (BE G C C) := h87
  have h366 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl h361)) h363
  have h367 : (BE G D D) ∨ (D = D) ∨ (BE G D D) := Or.inr (Or.inl h362)
  have h368 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl h362)) h364
  have h369 : BE B G E := h132
  have h370 : BE E G B := h120.1
  have h371 : SU B G C C E := ⟨h366, h369⟩
  have h372 : SU E G D D B := ⟨h368, h370⟩
  have h373 : EA C G E D G B := «lemma:supplements» B G C E G D C E D B h360 h371 h372
  have h374 : (EE C E D B) ∧ (EA G C E G D B) ∧ (EA G E C G B D) := «proposition:04» G C G D E B h348 h201 h373
  have h375 : EE C E D B := h374.1
  have h376 : EE D B C E := «lemma:congruencesymmetric» C E D B h375
  have h377 : EE B D C E := («lemma:congruenceflip» D B C E h376).2.1
  have h378 : EE B C C D := h216.1
  have h379 : EE C B D C := («lemma:congruenceflip» B C C D h378).1
  have h380 : EE C D D E := h237
  have h381 : CO B G E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h369))))
  have h382 : CO G E B := («lemma:collinearorder» E G B h134).1
  have h383 : CO G E G := Or.inr (Or.inl h37)
  have h384 : CO G B E := («lemma:collinearorder» B G E h381).1
  have h385 : CO G B G := Or.inr (Or.inl h37)
  have h386 : NC G E D := («lemma:NCorder» E G D h76).1
  have h387 : NE G B := («lemma:betweennotequal» E G B h370).1
  have h388 : NE G E := («lemma:betweennotequal» B G E h369).1
  have h389 : NC G B D := «lemma:NChelper» G E D G B h386 h383 h382 h387
  have h390 : NC G B C := («lemma:NCorder» B G C h215).1
  have h391 : NC G E C := «lemma:NChelper» G B C G E h390 h385 h384 h388
  have h392 : NE B D := («lemma:NCdistinct» G B D h389).2.1
  have h393 : NE C E := («lemma:NCdistinct» G C E h167).2.1
  have h394 : NE C B := («lemma:NCdistinct» C B D h350).1
  have h395 : NE C D := («lemma:NCdistinct» C D G h21).1
  have h396 : NE D E := («lemma:NCdistinct» G D E h41).2.1
  have h397 : NE D C := «lemma:inequalitysymmetric» C D h395
  have h398 : NE C G := «lemma:inequalitysymmetric» G C h363
  have h399 : NE D G := «lemma:inequalitysymmetric» G D h364
  have h400 : EE G C G B := h193
  have h401 : EE G C G D := h126
  have h402 : EE G D G C := h198
  have h403 : EE G D G E := h199
  have h404 : NC C B D := «lemma:circleNC» G C B D h400 h401 h398 h394 h395 h392
  have h405 : NC D C E := «lemma:circleNC» G D C E h402 h403 h399 h397 h396 h393
  have h406 : TR C B D := h404
  have h407 : TR D C E := h405
  have h408 : (EA B C D C D E) ∧ (EA D B C E C D) ∧ (EA C D B D E C) := «proposition:08» C B D D C E h406 h407 h379 h380 h377
  have h409 : EA B C D C D E := h408.1
  have h410 : EA C G D C G D := h173
  have h411 : EA C G D D G C := «lemma:ABCequalsCBA» C G D h218
  have h412 : EA F G E D G C := «lemma:equalanglesflip» E G F C G D h172
  have h413 : EA D G C F G E := «lemma:equalanglessymmetric» F G E D G C h412
  have h414 : EA C G D D G C := «lemma:equalanglestransitive» C G D D G C D G C h411 h303
  have h415 : EA C G D F G E := «lemma:equalanglestransitive» C G D D G C F G E h414 h413
  have h416 : D = D := «cn:equalityreflexive» D
  have h417 : E = E := «cn:equalityreflexive» E
  have h418 : NE G D := («lemma:NCdistinct» G D B h336).1
  have h419 : NE G E := («lemma:NCdistinct» G E C h391).1
  have h420 : (BE G D D) ∨ (D = D) ∨ (BE G D D) := h367
  have h421 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl h416)) h418
  have h422 : (BE G E E) ∨ (E = E) ∨ (BE G E E) := h80
  have h423 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl h417)) h419
  have h424 : BE C G F := h116.1
  have h425 : BE F G C := h133
  have h426 : SU C G D D F := ⟨h421, h424⟩
  have h427 : SU F G E E C := ⟨h423, h425⟩
  have h428 : EA D G F E G C := «lemma:supplements» C G D F G E D F E C h415 h426 h427
  have h429 : (EE D F E C) ∧ (EA G D F G E C) ∧ (EA G F D G C E) := «proposition:04» G D G E F C h403 h206 h428
  have h430 : EE D F E C := h429.1
  have h431 : EE E C D F := «lemma:congruencesymmetric» D F E C h430
  have h432 : EE C E D F := («lemma:congruenceflip» E C D F h431).2.1
  have h433 : EE C D D E := h237
  have h434 : EE D C E D := («lemma:congruenceflip» C D D E h433).1
  have h435 : EE D E E F := h240
  have h436 : CO C G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h424))))
  have h437 : CO G F C := («lemma:collinearorder» F G C h271).1
  have h438 : CO G F G := Or.inr (Or.inl h37)
  have h439 : CO G C F := («lemma:collinearorder» C G F h436).1
  have h440 : CO G C G := Or.inr (Or.inl h37)
  have h441 : NC G F E := («lemma:NCorder» E G F h226).2.1
  have h442 : NE G C := («lemma:betweennotequal» F G C h425).1
  have h443 : NE G F := («lemma:betweennotequal» C G F h424).1
  have h444 : NC G C E := «lemma:NChelper» G F E G C h441 h438 h437 h442
  have h445 : NC G C D := («lemma:NCorder» C G D h218).1
  have h446 : NC G F D := «lemma:NChelper» G C D G F h445 h440 h439 h443
  have h447 : NE C E := («lemma:NCdistinct» G C E h444).2.1
  have h448 : NE D F := («lemma:NCdistinct» G D F h154).2.1
  have h449 : NE D C := («lemma:NCdistinct» D C E h405).1
  have h450 : NE D E := («lemma:NCdistinct» G D E h41).2.1
  have h451 : NE E F := («lemma:NCdistinct» E G F h226).2.2.1
  have h452 : NE E D := «lemma:inequalitysymmetric» D E h450
  have h453 : NE D G := «lemma:inequalitysymmetric» G D h418
  have h454 : NE E G := «lemma:inequalitysymmetric» G E h419
  have h455 : EE G D G C := h198
  have h456 : EE G D G E := h199
  have h457 : EE G E G D := h203
  have h458 : EE G E G F := h204
  have h459 : NC D C E := «lemma:circleNC» G D C E h455 h456 h453 h449 h450 h447
  have h460 : NC E D F := «lemma:circleNC» G E D F h457 h458 h454 h452 h451 h448
  have h461 : TR D C E := h459
  have h462 : TR E D F := h460
  have h463 : (EA C D E D E F) ∧ (EA E C D F D E) ∧ (EA D E C E F D) := «proposition:08» D C E E D F h461 h462 h434 h435 h432
  have h464 : EA C D E D E F := h463.1
  have h465 : EA D G E C G D := h149
  have h466 : EA C G D D G C := «lemma:ABCequalsCBA» C G D h218
  have h467 : EA A G F D G C := «lemma:equalanglesflip» F G A C G D h245
  have h468 : EA D G C A G F := «lemma:equalanglessymmetric» A G F D G C h467
  have h469 : EA D G E D G C := «lemma:equalanglestransitive» D G E C G D D G C h465 h466
  have h470 : EA D G E A G F := «lemma:equalanglestransitive» D G E D G C A G F h469 h468
  have h471 : E = E := «cn:equalityreflexive» E
  have h472 : F = F := «cn:equalityreflexive» F
  have h473 : NE G E := («lemma:NCdistinct» G E C h391).1
  have h474 : NE G F := («lemma:NCdistinct» G F D h446).1
  have h475 : (BE G E E) ∨ (E = E) ∨ (BE G E E) := h80
  have h476 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl h471)) h473
  have h477 : (BE G F F) ∨ (F = F) ∨ (BE G F F) := Or.inr (Or.inl h472)
  have h478 : RA G F F := «lemma:ray4» G F F (Or.inr (Or.inl h472)) h474
  have h479 : BE D G A := h93
  have h480 : BE A G D := h7.1
  have h481 : SU D G E E A := ⟨h476, h479⟩
  have h482 : SU A G F F D := ⟨h478, h480⟩
  have h483 : EA E G A F G D := «lemma:supplements» D G E A G F E A F D h470 h481 h482
  have h484 : (EE E A F D) ∧ (EA G E A G F D) ∧ (EA G A E G D F) := «proposition:04» G E G F A D h458 h186 h483
  have h485 : EE E A F D := h484.1
  have h486 : EE F D E A := «lemma:congruencesymmetric» E A F D h485
  have h487 : EE D F E A := («lemma:congruenceflip» F D E A h486).2.1
  have h488 : EE D E E F := h240
  have h489 : EE E D F E := («lemma:congruenceflip» D E E F h488).1
  have h490 : EE E F F A := h242
  have h491 : CO D G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h479))))
  have h492 : CO G A D := («lemma:collinearorder» A G D h326).1
  have h493 : CO G A G := Or.inr (Or.inl h37)
  have h494 : CO G D A := («lemma:collinearorder» D G A h491).1
  have h495 : CO G D G := Or.inr (Or.inl h37)
  have h496 : NC G A F := («lemma:NCorder» A G F h156).1
  have h497 : NE G D := («lemma:betweennotequal» A G D h480).1
  have h498 : NE G A := («lemma:betweennotequal» D G A h479).1
  have h499 : NC G D F := «lemma:NChelper» G A F G D h496 h493 h492 h497
  have h500 : NC G D E := («lemma:NCorder» D G E h222).1
  have h501 : NC G A E := «lemma:NChelper» G D E G A h500 h495 h494 h498
  have h502 : NE D F := («lemma:NCdistinct» G D F h499).2.1
  have h503 : NE E A := («lemma:NCdistinct» G A E h501).2.2.2.2.1
  have h504 : NE E D := («lemma:NCdistinct» E D F h460).1
  have h505 : NE E F := («lemma:NCdistinct» E D F h460).2.2.1
  have h506 : NE F A := («lemma:NCdistinct» G F A h280).2.1
  have h507 : NE F E := «lemma:inequalitysymmetric» E F h505
  have h508 : NE E G := «lemma:inequalitysymmetric» G E h473
  have h509 : NE F G := «lemma:inequalitysymmetric» G F h474
  have h510 : EE G E G D := h203
  have h511 : EE G E G F := h204
  have h512 : EE G F G E := h208
  have h513 : EE G F G A := h130
  have h514 : NC E D F := «lemma:circleNC» G E D F h510 h511 h508 h504 h505 h502
  have h515 : NC F E A := «lemma:circleNC» G F E A h512 h513 h509 h507 h506 h503
  have h516 : TR E D F := h514
  have h517 : TR F E A := h515
  have h518 : (EA D E F E F A) ∧ (EA F D E A E F) ∧ (EA E F D F A E) := «proposition:08» E D F F E A h516 h517 h489 h490 h487
  have h519 : EA D E F E F A := h518.1
  have h520 : ON B J := h175
  have h521 : ON C J := h177
  have h522 : ON D J := h179
  have h523 : ON E J := h181
  have h524 : ON F J := h183
  have h525 : EE A B B C := h234
  have h526 : EE B C C D := h216.1
  have h527 : EE C D D E := h237
  have h528 : EE D E E F := h240
  have h529 : EE E F F A := h242
  have h530 : EA F A B A B C := h298.1
  have h531 : EA A B C B C D := h353.1
  have h532 : EA B C D C D E := h408.1
  have h533 : EA C D E D E F := h463.1
  have h534 : EA D E F E F A := h518.1
  have h535 : BE A G D := h7.1
  have h536 : BE B G E := h132
  have h537 : BE C G F := h116.1
  have h538 : (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (ON F J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E F) ∧ (EE E F F A) ∧ (EA F A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E F) ∧ (EA D E F E F A) ∧ (BE A G D) ∧ (BE B G E) ∧ (BE C G F) := ⟨h175, h177, h179, h181, h183, h234, h217, h237, h240, h242, h299, h354, h409, h464, h519, h8, h132, h117⟩
  exact ⟨B, C, D, E, F, h538⟩

end Euclid
