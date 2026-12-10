import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumassociative2
import EuclidLean.L_anglesumassociative3
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.Prop05
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20B» (E D C B P Q G : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : BE E P C) (h7 : BE B P D) (h8 : BE C Q G) (h9 : BE E Q B) (h10 : BE G E D) :
    DA B E C B D C := by
  have h11 : BE G Q C := «axiom:betweennesssymmetry» C Q G h8
  have h12 : BE B Q E := «axiom:betweennesssymmetry» E Q B h9
  have h13 : NE C B := («lemma:NCdistinct» D B C h3).2.2.2.2.1
  have h14 : NE D B := («lemma:NCdistinct» D B C h3).1
  have h15 : NE D E := («lemma:NCdistinct» E D C h5).2.2.2.1
  have h16 : NE E B := («lemma:betweennotequal» E Q B h9).2.2
  have h17 : RA E B Q := «lemma:ray4» E Q B (Or.inl h9) h16
  have h18 : BE D E G := «axiom:betweennesssymmetry» G E D h10
  have h19 : NE G E := («lemma:betweennotequal» G E D h10).2.1
  have h20 : CO E D G := Or.inr (Or.inr (Or.inr (Or.inl h18)))
  have h21 : E = E := «cn:equalityreflexive» E
  have h22 : CO E D E := Or.inr (Or.inl h21)
  have h23 : NC G E B := «lemma:NChelper» E D B G E h4 h20 h22 h19
  have h24 : EA G E B G E B := «lemma:equalanglesreflexive» G E B h23
  have h25 : G = G := «cn:equalityreflexive» G
  have h26 : NE E G := «lemma:inequalitysymmetric» G E h19
  have h27 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl h25)) h26
  have h28 : NE E B := («lemma:NCdistinct» G E B h23).2.1
  have h29 : EA G E B G E Q := «lemma:equalangleshelper» G E B G E B G Q h24 h27 h17
  have h30 : C = C := «cn:equalityreflexive» C
  have h31 : NE E C := («lemma:NCdistinct» E D C h5).2.2.1
  have h32 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h30)) h31
  have h33 : NC E B G := («lemma:NCorder» G E B h23).2.1
  have h34 : CO E B Q := «lemma:rayimpliescollinear» E B Q h17
  have h35 : CO E B E := Or.inr (Or.inl h21)
  have h36 : NE E Q := «lemma:raystrict» E B Q h17
  have h37 : NC E Q G := «lemma:NChelper» E B G E Q h33 h35 h34 h36
  have h38 : NC G Q E := («lemma:NCorder» E Q G h37).2.2.2.2
  have h39 : CO G Q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h40 : Q = Q := «cn:equalityreflexive» Q
  have h41 : CO G Q Q := Or.inr (Or.inr (Or.inl h40))
  have h42 : NE Q C := («lemma:betweennotequal» G Q C h11).1
  have h43 : NE C Q := «lemma:inequalitysymmetric» Q C h42
  have h44 : NC C Q E := «lemma:NChelper» G Q E C Q h38 h39 h41 h43
  have h45 : NC E Q C := («lemma:NCorder» C Q E h44).2.2.2.2
  have h46 : CO E Q E := Or.inr (Or.inl h21)
  have h47 : CO E B Q := «lemma:rayimpliescollinear» E B Q h17
  have h48 : CO E Q B := («lemma:collinearorder» E B Q h47).2.2.2.1
  have h49 : NE E B := «lemma:ray2» E B Q h17
  have h50 : NC E B C := «lemma:NChelper» E Q C E B h45 h46 h48 h49
  have h51 : NC B E C := («lemma:NCorder» E B C h50).1
  have h52 : EA B E C B E C := «lemma:equalanglesreflexive» B E C h51
  have h53 : EA B E C Q E C := «lemma:equalangleshelper» B E C B E C Q C h52 h17 h32
  have h54 : AS G E B B E C G E C := ⟨Q, h29, h53, h11⟩
  have h56 : NE E G := «lemma:inequalitysymmetric» G E h19
  have h57 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl h25)) h56
  have h58 : E = E := «cn:equalityreflexive» E
  have h59 : NE D E := («lemma:betweennotequal» D E G h18).2.1
  have h60 : D = D := «cn:equalityreflexive» D
  have h61 : CO E D D := Or.inr (Or.inr (Or.inl h60))
  have h62 : CO G E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h63 : CO E D G := («lemma:collinearorder» G E D h62).2.1
  have h64 : NE G D := («lemma:betweennotequal» G E D h10).2.2
  have h65 : NC G D B := «lemma:NChelper» E D B G D h4 h63 h61 h64
  have h66 : EA G D B G D B := «lemma:equalanglesreflexive» G D B h65
  have h67 : NE D G := («lemma:betweennotequal» D E G h18).2.2
  have h68 : RA D G G := «lemma:ray4» D G G (Or.inr (Or.inl h25)) h67
  have h69 : NE P D := («lemma:betweennotequal» B P D h7).1
  have h70 : NE D P := «lemma:inequalitysymmetric» P D h69
  have h71 : BE D P B := «axiom:betweennesssymmetry» B P D h7
  have h72 : RA D P B := «lemma:ray4» D B P (Or.inr (Or.inr (h71))) h70
  have h73 : RA D B P := «lemma:ray5» D P B h72
  have h74 : RA D G E := «lemma:ray4» D E G (Or.inl h18) h67
  have h75 : EA G D B G D B := «lemma:equalanglesreflexive» G D B h65
  have h76 : EA G D B E D P := «lemma:equalangleshelper» G D B G D B E P h75 h74 h73
  have h77 : NC B D C := («lemma:NCorder» D B C h3).1
  have h78 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h77
  have h79 : C = C := «cn:equalityreflexive» C
  have h80 : NE D C := («lemma:NCdistinct» B D C h77).2.1
  have h81 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h79)) h80
  have h82 : EA B D C P D C := «lemma:equalangleshelper» B D C B D C P C h78 h73 h81
  have h83 : AS G D B B D C E D C := ⟨P, h76, h82, h6⟩
  have h84 : NC E D C := h5
  have h85 : EA E D C E D C := «lemma:equalanglesreflexive» E D C h84
  have h86 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr (h18))) h59
  have h87 : EA E D C G D C := «lemma:equalangleshelper» E D C E D C G C h85 h86 h81
  have h88 : AS G D B B D C G D C := «lemma:angleaddition2» G D B B D C E D C G D C h83 h87
  have h91 : NC B D E := («lemma:NCorder» E D B h4).2.2.2.2
  have h92 : TR B D E := h91
  have h93 : BE D E G := «axiom:betweennesssymmetry» G E D h10
  have h94 : AS E B D B D E B E G := «proposition:32» B D E G h92 h93
  have h95 : TR E D B := h4
  have h96 : EE E D E B := h2
  have h97 : IS E D B := ⟨h95, h96⟩
  have h98 : EA E D B E B D := «proposition:05» E D B h97
  have h99 : EA E B D E D B := «lemma:equalanglessymmetric» E D B E B D h98
  have h100 : EA E D B B D E := «lemma:ABCequalsCBA» E D B h4
  have h101 : EA E B D B D E := «lemma:equalanglestransitive» E B D E D B B D E h99 h100
  have h102 : EA B D E E B D := «lemma:equalanglessymmetric» E B D B D E h101
  have h103 : EA E B D E D B := «lemma:equalanglessymmetric» E D B E B D h98
  have h104 : EA B D E E D B := «lemma:ABCequalsCBA» B D E h91
  have h105 : AS E D B E D B B E G := «lemma:anglesumrespectscongruence» E B D B D E B E G E D B E D B h94 h103 h104
  have h106 : B = B := «cn:equalityreflexive» B
  have h107 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h106)) h14
  have h108 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr (h93))) h59
  have h109 : EA E D B E D B := «lemma:equalanglesreflexive» E D B h4
  have h110 : EA E D B G D B := «lemma:equalangleshelper» E D B E D B G B h109 h108 h107
  have h111 : AS G D B G D B B E G := «lemma:anglesumrespectscongruence» E D B E D B B E G G D B G D B h105 h110 h110
  have h112 : NC B E G := («lemma:NCorder» E B G h33).1
  have h113 : EA B E G G E B := «lemma:ABCequalsCBA» B E G h112
  have h114 : AS G D B G D B G E B := «lemma:angleaddition2» G D B G D B B E G G E B h111 h113
  have h115 : DA G E B G D B := «lemma:sumofequalsisdouble» G D B G D B G E B h75 h114
  have h118 : NC C D E := («lemma:NCorder» E D C h84).2.2.2.2
  have h119 : TR C D E := h118
  have h120 : BE D E G := h18
  have h121 : AS E C D C D E C E G := «proposition:32» C D E G h119 h120
  have h122 : TR E D C := h84
  have h123 : EE E D E C := h1
  have h124 : IS E D C := ⟨h122, h123⟩
  have h125 : EA E D C E C D := «proposition:05» E D C h124
  have h126 : EA E C D E D C := «lemma:equalanglessymmetric» E D C E C D h125
  have h127 : EA E D C C D E := «lemma:ABCequalsCBA» E D C h84
  have h128 : EA E C D C D E := «lemma:equalanglestransitive» E C D E D C C D E h126 h127
  have h129 : EA C D E E C D := «lemma:equalanglessymmetric» E C D C D E h128
  have h130 : EA E C D E D C := «lemma:equalanglessymmetric» E D C E C D h125
  have h131 : EA C D E E D C := «lemma:ABCequalsCBA» C D E h118
  have h132 : AS E D C E D C C E G := «lemma:anglesumrespectscongruence» E C D C D E C E G E D C E D C h121 h130 h131
  have h133 : C = C := «cn:equalityreflexive» C
  have h134 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h133)) h80
  have h135 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr (h120))) h59
  have h136 : EA E D C E D C := «lemma:equalanglesreflexive» E D C h84
  have h137 : EA E D C G D C := «lemma:equalangleshelper» E D C E D C G C h136 h135 h134
  have h138 : AS G D C G D C C E G := «lemma:anglesumrespectscongruence» E D C E D C C E G G D C G D C h132 h137 h137
  have h139 : NC D E C := («lemma:NCorder» E D C h84).1
  have h140 : E = E := «cn:equalityreflexive» E
  have h141 : CO D E E := Or.inr (Or.inr (Or.inl h140))
  have h142 : CO D E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h120))))
  have h143 : NE G E := («lemma:betweennotequal» G E D h10).2.1
  have h144 : NC G E C := «lemma:NChelper» D E C G E h139 h142 h141 h143
  have h145 : NC C E G := («lemma:NCorder» G E C h144).2.2.2.2
  have h146 : EA C E G G E C := «lemma:ABCequalsCBA» C E G h145
  have h147 : AS G D C G D C G E C := «lemma:angleaddition2» G D C G D C C E G G E C h138 h146
  have h148 : NC G D C := «lemma:equalanglesNC» E D C G D C h137
  have h149 : EA G D C G D C := «lemma:equalanglesreflexive» G D C h148
  have h150 : DA G E C G D C := «lemma:sumofequalsisdouble» G D C G D C G E C h149 h147
  have h167 : NC E D B := h4
  have h168 : EA E D B E D B := «lemma:equalanglessymmetric» E D B E D B h109
  have h169 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr (h120))) h59
  have h170 : B = B := «cn:equalityreflexive» B
  have h171 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h170)) h14
  have h172 : EA E D B G D B := «lemma:equalangleshelper» E D B E D B G B h168 h169 h171
  have h173 : NC B D C := h77
  have h174 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h173
  have h175 : RA D P B := «lemma:ray5» D B P h73
  have h176 : C = C := «cn:equalityreflexive» C
  have h177 : NE D C := («lemma:NCdistinct» B D C h173).2.1
  have h178 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h176)) h177
  have h179 : D = D := «cn:equalityreflexive» D
  have h180 : CO B D D := Or.inr (Or.inr (Or.inl h179))
  have h181 : CO D B P := «lemma:rayimpliescollinear» D B P h73
  have h182 : CO B D P := («lemma:collinearorder» D B P h181).1
  have h183 : NE D P := «lemma:ray2» D P B h175
  have h184 : NE P D := «lemma:inequalitysymmetric» D P h183
  have h185 : NC P D C := «lemma:NChelper» B D C P D h173 h182 h180 h184
  have h186 : EA B D C P D C := «lemma:equalangleshelper» B D C B D C P C h174 h73 h178
  have h187 : EA P D C B D C := «lemma:equalanglessymmetric» B D C P D C h186
  have h188 : EE E D E C := h1
  have h189 : NC E D C := h5
  have h190 : TR E D C := h189
  have h191 : IS E D C := ⟨h190, h188⟩
  have h192 : EA E D C E C D := «proposition:05» E D C h191
  have h193 : BE C P E := «axiom:betweennesssymmetry» E P C h6
  have h194 : NE C E := («lemma:betweennotequal» C P E h193).2.2
  have h195 : RA C E P := «lemma:ray4» C P E (Or.inl h193) h194
  have h196 : D = D := «cn:equalityreflexive» D
  have h197 : NE C D := («lemma:NCdistinct» C D E h118).1
  have h198 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h196)) h197
  have h199 : NC G D C := h148
  have h200 : CO G D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h10)))))
  have h201 : CO G D D := Or.inr (Or.inr (Or.inl h196))
  have h202 : NE E D := («lemma:betweennotequal» G E D h10).1
  have h203 : NC E D C := «lemma:NChelper» G D C E D h199 h200 h201 h202
  have h204 : NC E C D := («lemma:NCorder» D E C h139).2.1
  have h205 : CO E C C := Or.inr (Or.inr (Or.inl h176))
  have h206 : CO E C P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h6)))))
  have h207 : NE P C := («lemma:betweennotequal» E P C h6).1
  have h208 : NC P C D := «lemma:NChelper» E C D P C h204 h206 h205 h207
  have h209 : EA P C D P C D := «lemma:equalanglesreflexive» P C D h208
  have h210 : RA C P E := «lemma:ray5» C E P h195
  have h211 : RA C D D := h198
  have h212 : EA P C D E C D := «lemma:equalangleshelper» P C D P C D E D h209 h210 h211
  have h213 : RA D G E := «lemma:ray4» D E G (Or.inl h120) h67
  have h214 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h176)) h177
  have h215 : NC E C D := h204
  have h216 : EA E C D E C D := «lemma:equalanglesreflexive» E C D h215
  have h217 : EA E C D G D C := «lemma:equalangleshelper» E C D E D C G C h130 h169 h214
  have h218 : BE C P E := «axiom:betweennesssymmetry» E P C h6
  have h219 : NC D C P := («lemma:NCorder» P D C h185).2.1
  have h220 : TR D C P := h219
  have h221 : AS P D C D C P D P E := «proposition:32» D C P E h220 h218
  have h222 : EA P D C B D C := «lemma:equalangleshelper» P D C B D C B C h187 h171 h214
  have h223 : EA D C P D C P := «lemma:equalanglesreflexive» D C P h219
  have h224 : EA D C P D C E := «lemma:equalangleshelper» D C P D C P D E h223 h211 h210
  have h225 : IS E D C := ⟨h190, h188⟩
  have h226 : EA E D C E C D := «proposition:05» E D C h225
  have h227 : EA C D E D C E := «lemma:equalanglesflip» E D C E C D h226
  have h228 : EA D C E C D E := «lemma:equalanglessymmetric» C D E D C E h227
  have h229 : EA C D E C D E := «lemma:equalanglesreflexive» C D E h118
  have h230 : EA C D E C D G := «lemma:equalangleshelper» C D E C D E C G h229 h214 h169
  have h231 : NC C D G := («lemma:NCorder» G D C h199).2.2.2.2
  have h232 : EA C D G G D C := «lemma:ABCequalsCBA» C D G h231
  have h233 : EA C D E G D C := «lemma:equalanglestransitive» C D E C D G G D C h230 h232
  have h234 : EA D C E G D C := «lemma:equalanglestransitive» D C E C D E G D C h228 h233
  have h235 : EA D C E G D C := h234
  have h236 : EA D C P D C E := h224
  have h237 : EA D C P G D C := «lemma:equalanglestransitive» D C P D C E G D C h236 h235
  have h238 : AS B D C G D C D P E := «lemma:anglesumrespectscongruence» P D C D C P D P E B D C G D C h221 h222 h237
  have h239 : AS G D B B D C G D C := h88
  have h240 : AS B D C G D B G D C := («lemma:anglesumcommutative» G D B B D C G D C h239).2
  obtain ⟨U, V, W, h241⟩ := «lemma:anglesumassociative3» B D C G D B G D C B D C D P E h240 h238
  have h242 : AS U V W G D B D P E := «lemma:anglesumassociative2» B D C G D B G D C B D C D P E U V W G D C h240 h238 h241 h239
  have h243 : NC D P E := «lemma:anglesumNC» U V W G D B D P E h242
  have h245 : EA D P E E P D := «lemma:ABCequalsCBA» D P E h243
  have h246 : AS U V W G D B E P D := «lemma:angleaddition2» U V W G D B D P E E P D h242 h245
  have h247 : NC E P D := «lemma:equalanglesNC» D P E E P D h245
  have h248 : NC D P E := («lemma:NCorder» E P D h247).2.2.2.2
  have h249 : CO D P B := «lemma:rayimpliescollinear» D P B h175
  have h250 : P = P := «cn:equalityreflexive» P
  have h251 : CO D P P := Or.inr (Or.inr (Or.inl h250))
  have h264 : NE B P := by
    intro h252
    have h253 : EE E B E B := «cn:congruencereflexive» E B
    have h254 : EE E P E B := by subst h252; exact h253
    have h255 : EE E P E P := «cn:congruencereflexive» E P
    have h256 : LT E P E C := ⟨P, h6, h255⟩
    have h257 : LT E B E C := «lemma:lessthancongruence2» E P E C E B h256 h254
    have h258 : EE E B E D := «lemma:congruencesymmetric» E D E B h96
    have h259 : EE E B E C := «lemma:congruencetransitive» E B E D E C h258 h188
    have h260 : LT E C E C := «lemma:lessthancongruence2» E B E C E C h257 h259
    have h261 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h176)) h31
    have h262 : BE E C C := «lemma:lessthanbetween» E C C h260 h261
    have h263 : NE C C := («lemma:betweennotequal» E C C h262).1
    exact h263 h30
  have h265 : NC B P E := «lemma:NChelper» D P E B P h248 h249 h251 h264
  have h266 : NC E P B := («lemma:NCorder» B P E h265).2.2.2.2
  have h267 : TR E P B := h266
  have h269 : NC E B P := («lemma:NCorder» B P E h265).2.2.1
  have h270 : TR E B P := h269
  have h271 : AS P E B E B P E P D := «proposition:32» E B P D h270 h7
  have h272 : EA E D B E B D := h98
  have h273 : EA E B D E D B := «lemma:equalanglessymmetric» E D B E B D h272
  have h274 : EA E D B G D B := h110
  have h275 : EA G D B E D B := «lemma:equalanglessymmetric» E D B G D B h274
  have h276 : EA G D B E B D := «lemma:equalanglestransitive» G D B E D B E B D h275 h272
  have h277 : EA E B D G D B := «lemma:equalanglessymmetric» G D B E B D h276
  have h278 : NC P E B := («lemma:NCorder» E P B h266).1
  have h279 : EA P E B B E P := «lemma:ABCequalsCBA» P E B h278
  have h280 : EA E B P E B P := «lemma:equalanglesreflexive» E B P h269
  have h281 : E = E := «cn:equalityreflexive» E
  have h282 : NE B E := («lemma:betweennotequal» B Q E h12).2.2
  have h283 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl h281)) h282
  have h284 : NE B P := («lemma:betweennotequal» B P D h7).2.1
  have h285 : RA B P D := «lemma:ray4» B D P (Or.inr (Or.inr (h7))) h284
  have h286 : RA B D P := «lemma:ray5» B P D h285
  have h287 : EA E B P E B D := «lemma:equalangleshelper» E B P E B P E D h280 h283 h285
  have h288 : EA E B P G D B := «lemma:equalanglestransitive» E B P E B D G D B h287 h277
  have h289 : AS B E P G D B E P D := «lemma:anglesumrespectscongruence» P E B E B P E P D B E P G D B h271 h279 h288
  have h291 : AS U V W G D B D P E := h242
  have h292 : NC D P E := h243
  have h293 : EA D P E E P D := «lemma:ABCequalsCBA» D P E h292
  have h294 : AS U V W G D B E P D := «lemma:angleaddition2» U V W G D B D P E E P D h291 h293
  have h295 : AS G D B U V W E P D := («lemma:anglesumcommutative» U V W G D B D P E h291).1
  have h296 : AS G D B B E P E P D := («lemma:anglesumcommutative» B E P G D B E P D h289).2
  have h297 : EA U V W B E P := «lemma:anglesubtraction» G D B U V W E P D B E P h295 h296
  have h300 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h170)) h49
  have h301 : RA E C P := «lemma:ray4» E P C (Or.inl h6) h31
  have h302 : RA E P C := «lemma:ray5» E C P h301
  have h303 : NC B E P := («lemma:NCorder» E B P h269).1
  have h304 : EA B E P B E P := «lemma:equalanglesreflexive» B E P h303
  have h305 : EA B E P B E C := «lemma:equalangleshelper» B E P B E P B C h304 h300 h302
  have h306 : EA U V W B E C := «lemma:equalanglestransitive» U V W B E P B E C h297 h305
  have h307 : AS B D C B D C B E C := «lemma:angleaddition2» B D C B D C U V W B E C h241 h306
  have h308 : DA B E C B D C := «lemma:doublesum» B D C B E C h307
  exact h308

end Euclid
