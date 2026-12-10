import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6a
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumassociative
import EuclidLean.L_anglesumassociative2
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_crossbar
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop09

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sumsofdoubles» (F E B A C H : 𝕄) (h1 : DA F E B F A B) (h2 : DA F E C F A C) (h3 : AS B E F F E C B E C) (h4 : AS B A F F A C B A C) (h5 : BE A E H) (h6 : BE B H C) (h7 : BE A E F) :
    DA B E C B A C := by
  have h8 : AS F A C F A C F E C := «lemma:doublesum2» F E C F A C h2
  have h9 : NC F E C := «lemma:anglesumNC» F A C F A C F E C h8
  obtain ⟨P, h10⟩ := «proposition:09» F E C h9
  have h11 : EA F E P P E C := h10.1
  have h12 : IA F E C P := h10.2
  obtain ⟨X, Y, h13⟩ := id h12
  have h14 : RA E F X := h13.1
  have h15 : RA E C Y := h13.2.1
  have h16 : BE X P Y := h13.2.2
  have h17 : NC F E C := h9
  have h18 : CO E F X := «lemma:rayimpliescollinear» E F X h14
  have h19 : CO F E X := («lemma:collinearorder» E F X h18).1
  have h20 : NE E X := «lemma:raystrict» E F X h14
  have h21 : NE X E := «lemma:inequalitysymmetric» E X h20
  have h22 : E = E := «cn:equalityreflexive» E
  have h23 : CO F E E := Or.inr (Or.inr (Or.inl h22))
  have h24 : NC X E C := «lemma:NChelper» F E C X E h17 h19 h23 h21
  have h25 : NC E C X := («lemma:NCorder» X E C h24).2.1
  have h26 : CO E C Y := «lemma:rayimpliescollinear» E C Y h15
  have h27 : CO E C E := Or.inr (Or.inl h22)
  have h28 : NE E Y := «lemma:raystrict» E C Y h15
  have h29 : NE Y E := «lemma:inequalitysymmetric» E Y h28
  have h30 : NC E Y X := «lemma:NChelper» E C X E Y h25 h27 h26 h28
  have h31 : NC X E Y := («lemma:NCorder» E Y X h30).2.2.1
  have h32 : NE E X := «lemma:raystrict» E F X h14
  have h33 : X = X := «cn:equalityreflexive» X
  have h34 : Y = Y := «cn:equalityreflexive» Y
  have h35 : RA E X X := «lemma:ray4» E X X (Or.inr (Or.inl h33)) h32
  have h36 : RA E Y Y := «lemma:ray4» E Y Y (Or.inr (Or.inl h34)) h28
  have h37 : EE X Y X Y := «cn:congruencereflexive» X Y
  have h38 : EE E X E X := «cn:congruencereflexive» E X
  have h39 : EE E Y E Y := «cn:congruencereflexive» E Y
  have h40 : EA X E Y F E C := ⟨X, Y, X, Y, h35, h36, h14, h15, h38, h39, h37, h31⟩
  have h41 : EA P E C F E P := «lemma:equalanglessymmetric» F E P P E C h11
  have h42 : NC F E P := «lemma:equalanglesNC» P E C F E P h41
  have h43 : NC P E C := «lemma:equalanglesNC» F E P P E C h11
  have h44 : EA F E P F E P := «lemma:equalanglesreflexive» F E P h42
  have h45 : EA P E C P E C := «lemma:equalanglesreflexive» P E C h43
  have h46 : EE E P E P := «cn:congruencereflexive» E P
  have h47 : EE X P X P := «cn:congruencereflexive» X P
  have h48 : P = P := «cn:equalityreflexive» P
  have h49 : NE E P := («lemma:NCdistinct» F E P h42).2.1
  have h50 : RA E P P := «lemma:ray4» E P P (Or.inr (Or.inl h48)) h49
  have h51 : EA F E P X E P := ⟨X, P, X, P, h14, h50, h35, h50, h38, h46, h47, h42⟩
  have h52 : RA E C Y := h13.2.1
  have h53 : Y = Y := «cn:equalityreflexive» Y
  have h54 : RA E Y Y := «lemma:ray4» E Y Y (Or.inr (Or.inl h53)) h28
  have h55 : EE E Y E Y := «cn:congruencereflexive» E Y
  have h56 : EE P Y P Y := «cn:congruencereflexive» P Y
  have h57 : EA P E C P E Y := ⟨P, Y, P, Y, h50, h52, h50, h54, h46, h55, h56, h43⟩
  have h58 : BE X P Y := h13.2.2
  have h59 : AS F E P P E C X E Y := ⟨P, h51, h57, h58⟩
  have h60 : EA X E Y F E C := h40
  have h61 : AS F E P P E C F E C := «lemma:angleaddition2» F E P P E C X E Y F E C h59 h60
  have h62 : EA P E C F E P := h41
  have h63 : AS F E P F E P F E C := «lemma:anglesumrespectscongruence» F E P P E C F E C F E P F E P h61 h44 h62
  have h64 : DA F E C F E P := «lemma:doublesum» F E P F E C h63
  have h65 : DA F E C F A C := h2
  have h66 : EA F E P F A C := «lemma:anglebisectorunique» F E C F E P F A C h64 h65
  have h68 : AS F A B F A B F E B := «lemma:doublesum2» F E B F A B h1
  have h69 : NC F E B := «lemma:anglesumNC» F A B F A B F E B h68
  obtain ⟨Q, h70⟩ := «proposition:09» F E B h69
  have h71 : EA F E Q Q E B := h70.1
  have h72 : IA F E B Q := h70.2
  obtain ⟨x, y, h73⟩ := id h72
  have h74 : RA E F x := h73.1
  have h75 : RA E B y := h73.2.1
  have h76 : BE x Q y := h73.2.2
  have h77 : NC F E B := h69
  have h78 : CO E F x := «lemma:rayimpliescollinear» E F x h74
  have h79 : CO F E x := («lemma:collinearorder» E F x h78).1
  have h80 : NE E x := «lemma:raystrict» E F x h74
  have h81 : NE x E := «lemma:inequalitysymmetric» E x h80
  have h82 : NC x E B := «lemma:NChelper» F E B x E h77 h79 h23 h81
  have h83 : NC E B x := («lemma:NCorder» x E B h82).2.1
  have h84 : CO E B y := «lemma:rayimpliescollinear» E B y h75
  have h85 : CO E B E := Or.inr (Or.inl h22)
  have h86 : NE E y := «lemma:raystrict» E B y h75
  have h87 : NE y E := «lemma:inequalitysymmetric» E y h86
  have h88 : NC E y x := «lemma:NChelper» E B x E y h83 h85 h84 h86
  have h89 : NC x E y := («lemma:NCorder» E y x h88).2.2.1
  have h90 : NE E x := «lemma:raystrict» E F x h74
  have h91 : x = x := «cn:equalityreflexive» x
  have h92 : y = y := «cn:equalityreflexive» y
  have h93 : RA E x x := «lemma:ray4» E x x (Or.inr (Or.inl h91)) h90
  have h94 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl h92)) h86
  have h95 : EE x y x y := «cn:congruencereflexive» x y
  have h96 : EE E x E x := «cn:congruencereflexive» E x
  have h97 : EE E y E y := «cn:congruencereflexive» E y
  have h98 : EA x E y F E B := ⟨x, y, x, y, h93, h94, h74, h75, h96, h97, h95, h89⟩
  have h99 : EA Q E B F E Q := «lemma:equalanglessymmetric» F E Q Q E B h71
  have h100 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q h99
  have h101 : NC Q E B := «lemma:equalanglesNC» F E Q Q E B h71
  have h102 : EA F E Q F E Q := «lemma:equalanglesreflexive» F E Q h100
  have h103 : EA Q E B Q E B := «lemma:equalanglesreflexive» Q E B h101
  have h104 : EE E Q E Q := «cn:congruencereflexive» E Q
  have h105 : EE x Q x Q := «cn:congruencereflexive» x Q
  have h106 : Q = Q := «cn:equalityreflexive» Q
  have h107 : NE E Q := («lemma:NCdistinct» F E Q h100).2.1
  have h108 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl h106)) h107
  have h109 : EA F E Q x E Q := ⟨x, Q, x, Q, h74, h108, h93, h108, h96, h104, h105, h100⟩
  have h110 : RA E B y := h73.2.1
  have h111 : y = y := «cn:equalityreflexive» y
  have h112 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl h111)) h86
  have h113 : EE E y E y := «cn:congruencereflexive» E y
  have h114 : EE Q y Q y := «cn:congruencereflexive» Q y
  have h115 : EA Q E B Q E y := ⟨Q, y, Q, y, h108, h110, h108, h112, h104, h113, h114, h101⟩
  have h116 : BE x Q y := h73.2.2
  have h117 : AS F E Q Q E B x E y := ⟨Q, h109, h115, h116⟩
  have h118 : EA x E y F E B := h98
  have h119 : AS F E Q Q E B F E B := «lemma:angleaddition2» F E Q Q E B x E y F E B h117 h118
  have h120 : EA Q E B F E Q := h99
  have h121 : AS F E Q F E Q F E B := «lemma:anglesumrespectscongruence» F E Q Q E B F E B F E Q F E Q h119 h102 h120
  have h122 : DA F E B F E Q := «lemma:doublesum» F E Q F E B h121
  have h123 : DA F E B F A B := h1
  have h124 : EA F E Q F A B := «lemma:anglebisectorunique» F E B F E Q F A B h122 h123
  have h126 : AS F E P F E P F E C := h63
  have h127 : AS F E Q F E Q F E B := h121
  have h129 : NC B A C := «lemma:anglesumNC» B A F F A C B A C h4
  have h130 : NE A B := («lemma:NCdistinct» B A C h129).2.2.2.1
  have h131 : B = B := «cn:equalityreflexive» B
  have h132 : NC F E B := «lemma:anglesumNC» F E Q F E Q F E B h127
  have h133 : NE E B := («lemma:NCdistinct» E B x h83).1
  have h134 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h131)) h133
  have h135 : NC F E B := «lemma:anglesumNC» F E Q F E Q F E B h127
  have h136 : NE E F := («lemma:NCdistinct» F E B h135).2.2.2.1
  have h137 : NE A E := («lemma:betweennotequal» A E F h7).2.1
  have h138 : RA A E H := «lemma:ray4» A H E (Or.inr (Or.inr (h5))) h137
  have h139 : NE A E := («lemma:betweennotequal» A E F h7).2.1
  have h140 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h7))) h139
  have h141 : BE A E F := h7
  have h142 : BE A E H := h5
  have h143 : RA E F H := ⟨A, h142, h141⟩
  have h144 : B = B := «cn:equalityreflexive» B
  have h145 : H = H := «cn:equalityreflexive» H
  have h146 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h144)) h133
  have h147 : NE E H := («lemma:betweennotequal» A E H h142).1
  have h148 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl h145)) h147
  have h149 : EE E B E B := «cn:congruencereflexive» E B
  have h150 : EE E H E H := «cn:congruencereflexive» E H
  have h151 : EE B H B H := «cn:congruencereflexive» B H
  have h152 : NC B E F := («lemma:NCorder» F E B h135).2.2.2.2
  have h153 : EA B E F B E H := ⟨B, H, B, H, h146, h143, h146, h148, h149, h150, h151, h152⟩
  have h156 : NC C A B := («lemma:NCorder» B A C h129).2.2.2.2
  have h157 : NE A C := («lemma:NCdistinct» B A C h129).2.1
  have h158 : C = C := «cn:equalityreflexive» C
  have h159 : NC F E C := «lemma:anglesumNC» F E P F E P F E C h126
  have h160 : NE E C := («lemma:NCdistinct» E C X h25).1
  have h161 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h158)) h160
  have h162 : NC F E C := «lemma:anglesumNC» F E P F E P F E C h126
  have h163 : C = C := «cn:equalityreflexive» C
  have h164 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h163)) h160
  have h165 : EE E C E C := «cn:congruencereflexive» E C
  have h166 : EE C H C H := «cn:congruencereflexive» C H
  have h167 : NC C E F := («lemma:NCorder» F E C h162).2.2.2.2
  have h168 : EA C E F C E H := ⟨C, H, C, H, h164, h143, h164, h148, h165, h150, h166, h167⟩
  have h169 : EA C E F F E C := «lemma:ABCequalsCBA» C E F h167
  have h170 : EA F E C C E F := «lemma:equalanglessymmetric» C E F F E C h169
  have h171 : EA F E C C E H := «lemma:equalanglestransitive» F E C C E F C E H h170 h168
  have h172 : NC C E H := «lemma:equalanglesNC» F E C C E H h171
  have h173 : EA C E H H E C := «lemma:ABCequalsCBA» C E H h172
  have h174 : EA F E C H E C := «lemma:equalanglestransitive» F E C C E H H E C h171 h173
  have h175 : EA H E C F E C := «lemma:equalanglessymmetric» F E C H E C h174
  have h176 : EA B E F B E H := h153
  have h177 : AS B E F F E C B E C := ⟨H, h176, h174, h6⟩
  have h179 : RA E F H := h143
  have h180 : RA E H F := «lemma:ray5» E F H h179
  have h181 : F = F := «cn:equalityreflexive» F
  have h182 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h181)) h136
  have h183 : EE E F E F := «cn:congruencereflexive» E F
  have h184 : EE E Q E Q := «cn:congruencereflexive» E Q
  have h185 : EE Q F Q F := «cn:congruencereflexive» Q F
  have h186 : Q = Q := «cn:equalityreflexive» Q
  have h187 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl h186)) h107
  have h188 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q h120
  have h189 : NC Q E F := («lemma:NCorder» F E Q h188).2.2.2.2
  have h190 : EA Q E F Q E H := ⟨Q, F, Q, F, h187, h182, h187, h180, h184, h183, h185, h189⟩
  have h192 : RA E F F := h182
  have h193 : P = P := «cn:equalityreflexive» P
  have h194 : RA E P P := «lemma:ray4» E P P (Or.inr (Or.inl h193)) h49
  have h195 : RA E H F := h180
  have h196 : EE E P E P := «cn:congruencereflexive» E P
  have h197 : EE E F E F := h183
  have h198 : EE F P F P := «cn:congruencereflexive» F P
  have h199 : NC F E P := «lemma:equalanglesNC» P E C F E P h62
  have h200 : EA F E P H E P := ⟨F, P, F, P, h192, h194, h195, h194, h197, h196, h198, h199⟩
  have h202 : RA E Y C := «lemma:ray5» E C Y h52
  have h203 : RA E F X := h13.1
  have h204 : RA E X H := «lemma:ray3» E F X H h203 h179
  have h205 : EA C E F F E C := h169
  have h206 : NC F E C := «lemma:equalanglesNC» C E F F E C h205
  have h207 : NC F C E := («lemma:NCorder» C E F h167).2.2.1
  have h208 : NC X E Y := h31
  have h209 : TR X E Y := h208
  have h210 : BE X P Y := h13.2.2
  obtain ⟨s, h211⟩ := «lemma:crossbar» X E Y P H C h209 h210 h204 h202
  have h212 : RA E P s := h211.1
  have h213 : BE H s C := h211.2
  have h215 : RA E y B := «lemma:ray5» E B y h110
  have h216 : RA E F x := h73.1
  have h217 : RA E x H := «lemma:ray3» E F x H h216 h179
  have h218 : NC F E B := «lemma:equalanglesNC» x E y F E B h118
  have h219 : NC F B E := («lemma:NCorder» B E F h152).2.2.1
  have h220 : NC x E y := h89
  have h221 : TR x E y := h220
  have h222 : BE x Q y := h73.2.2
  obtain ⟨r, h223⟩ := «lemma:crossbar» x E y Q H B h221 h222 h217 h215
  have h224 : RA E Q r := h223.1
  have h225 : BE H r B := h223.2
  have h227 : BE B H C := h6
  have h228 : BE B r H := «axiom:betweennesssymmetry» H r B h225
  have h229 : BE r H C := «lemma:3.6a» B r H C h228 h227
  have h230 : BE H s C := h211.2
  have h231 : BE r H s := «axiom:innertransitivity» r H C s h229 h230
  have h233 : RA E Q r := h223.1
  have h234 : RA E F H := h143
  have h235 : r = r := «cn:equalityreflexive» r
  have h236 : NE E r := «lemma:raystrict» E Q r h233
  have h237 : RA E r r := «lemma:ray4» E r r (Or.inr (Or.inl h235)) h236
  have h238 : H = H := «cn:equalityreflexive» H
  have h239 : NE E H := «lemma:raystrict» E F H h234
  have h240 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl h238)) h239
  have h241 : EE E r E r := «cn:congruencereflexive» E r
  have h242 : EE E H E H := «cn:congruencereflexive» E H
  have h243 : EE r H r H := «cn:congruencereflexive» r H
  have h244 : NC Q E F := h189
  have h245 : EA Q E F r E H := ⟨r, H, r, H, h233, h234, h237, h240, h241, h242, h243, h244⟩
  have h247 : RA E P s := h211.1
  have h248 : s = s := «cn:equalityreflexive» s
  have h249 : NE E s := «lemma:raystrict» E P s h247
  have h250 : RA E s s := «lemma:ray4» E s s (Or.inr (Or.inl h248)) h249
  have h251 : EE E s E s := «cn:congruencereflexive» E s
  have h252 : EE s H s H := «cn:congruencereflexive» s H
  have h253 : NC P E F := («lemma:NCorder» F E P h199).2.2.2.2
  have h254 : EA P E F s E H := ⟨s, H, s, H, h247, h234, h250, h240, h251, h242, h252, h253⟩
  have h255 : EA F E P H E s := «lemma:equalanglesflip» P E F s E H h254
  have h256 : AS Q E F F E P r E s := ⟨H, h245, h255, h231⟩
  have h259 : RA E Q r := h223.1
  have h260 : RA E P s := h211.1
  have h261 : EE E s E s := «cn:congruencereflexive» E s
  have h262 : EE E r E r := «cn:congruencereflexive» E r
  have h263 : EE r s r s := «cn:congruencereflexive» r s
  have h264 : NC r E s := «lemma:anglesumNC» Q E F F E P r E s h256
  have h265 : EA r E s Q E P := ⟨r, s, r, s, h237, h250, h259, h260, h262, h261, h263, h264⟩
  have h266 : AS Q E F F E P Q E P := «lemma:angleaddition2» Q E F F E P r E s Q E P h256 h265
  have h267 : AS F E P Q E F Q E P := («lemma:anglesumcommutative» Q E F F E P Q E P h266).2
  have h269 : AS B E F F E C B E C := h3
  have h271 : RA E B y := h73.2.1
  have h272 : y = y := «cn:equalityreflexive» y
  have h273 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl h272)) h86
  have h274 : RA E Q r := h223.1
  have h275 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl h186)) h107
  have h276 : NC B E Q := («lemma:NCorder» Q E B h101).2.2.2.2
  have h277 : EE E x E x := «cn:congruencereflexive» E x
  have h278 : EE E y E y := «cn:congruencereflexive» E y
  have h279 : EE y Q y Q := «cn:congruencereflexive» y Q
  have h280 : EA B E Q y E Q := ⟨y, Q, y, Q, h271, h275, h273, h275, h278, h184, h279, h276⟩
  have h281 : RA E F x := h73.1
  have h282 : x = x := «cn:equalityreflexive» x
  have h283 : RA E x x := «lemma:ray4» E x x (Or.inr (Or.inl h282)) h90
  have h284 : NC Q E F := («lemma:NCorder» F E Q h188).2.2.2.2
  have h285 : EA Q E F Q E x := ⟨r, H, r, H, h274, h234, h274, h217, h262, h242, h243, h284⟩
  have h286 : BE y Q x := «axiom:betweennesssymmetry» x Q y h222
  have h287 : AS B E Q Q E F y E x := ⟨Q, h280, h285, h286⟩
  have h288 : NC y E x := «lemma:anglesumNC» B E Q Q E F y E x h287
  have h289 : RA E y y := h94
  have h290 : RA E x x := h93
  have h291 : RA E B y := h73.2.1
  have h292 : RA E F x := h73.1
  have h293 : EE E y E y := h97
  have h294 : EE E x E x := h96
  have h295 : EE y x y x := «cn:congruencereflexive» y x
  have h296 : EA y E x B E F := ⟨y, x, y, x, h289, h290, h291, h292, h293, h294, h295, h288⟩
  have h297 : AS B E Q Q E F B E F := «lemma:angleaddition2» B E Q Q E F y E x B E F h287 h296
  have h298 : NC B E F := «lemma:anglesumNC» B E Q Q E F B E F h297
  have h299 : RA E B B := h134
  have h300 : RA E F H := h143
  have h301 : RA E H H := h148
  have h302 : EE E B E B := h149
  have h303 : EE E H E H := h150
  have h304 : EE B H B H := h151
  have h305 : EA B E F B E H := ⟨B, H, B, H, h299, h300, h299, h301, h302, h303, h304, h298⟩
  have h306 : NC F E P := «lemma:equalanglesNC» P E C F E P h62
  have h307 : RA E F H := h143
  have h308 : RA E H H := h148
  have h309 : RA E P s := h211.1
  have h310 : RA E s s := h250
  have h311 : EE E H E H := h150
  have h312 : EE E s E s := h251
  have h313 : EE H s H s := «cn:congruencereflexive» H s
  have h314 : EA F E P H E s := ⟨H, s, H, s, h307, h309, h308, h310, h311, h312, h313, h306⟩
  have h315 : BE B r H := h228
  have h316 : BE r H s := h231
  have h317 : BE B H s := «axiom:innertransitivity» B H C s h227 h230
  have h318 : AS B E F F E P B E s := ⟨H, h305, h314, h317⟩
  have h319 : NC B E s := «lemma:anglesumNC» B E F F E P B E s h318
  have h320 : RA E B B := h134
  have h321 : RA E P s := h211.1
  have h322 : RA E s s := h250
  have h323 : EE E B E B := h149
  have h324 : EE E s E s := h251
  have h325 : EE B s B s := «cn:congruencereflexive» B s
  have h326 : EA B E s B E P := ⟨B, s, B, s, h320, h322, h320, h321, h323, h324, h325, h319⟩
  have h327 : AS B E F F E P B E P := «lemma:angleaddition2» B E F F E P B E s B E P h318 h326
  have h328 : AS Q E F F E P Q E P := h266
  have h329 : AS B E Q Q E P B E P := «lemma:anglesumassociative» B E Q Q E F B E F F E P B E P Q E P h297 h327 h328
  have h330 : NC B E P := «lemma:anglesumNC» B E Q Q E P B E P h329
  have h331 : NC P E C := «lemma:equalanglesNC» P E C P E C h45
  have h332 : RA E P s := h211.1
  have h333 : RA E s s := h250
  have h334 : RA E C C := h161
  have h335 : RA E B B := h134
  have h336 : EE E s E s := h251
  have h337 : EE E C E C := h165
  have h338 : EE s C s C := «cn:congruencereflexive» s C
  have h339 : EE B s B s := «cn:congruencereflexive» B s
  have h340 : EA B E P B E s := ⟨B, s, B, s, h335, h332, h335, h333, h323, h336, h339, h330⟩
  have h341 : EA P E C s E C := ⟨s, C, s, C, h332, h334, h333, h334, h336, h337, h338, h331⟩
  have h342 : BE B s C := «lemma:3.5b» B H C s h227 h230
  have h343 : AS B E P P E C B E C := ⟨s, h340, h341, h342⟩
  have h344 : AS P E C B E P B E C := («lemma:anglesumcommutative» B E P P E C B E C h343).2
  have h345 : AS Q E P B E Q B E P := («lemma:anglesumcommutative» B E Q Q E P B E P h329).2
  have h346 : EA F E P P E C := h10.1
  have h347 : AS B E P P E C B E C := h343
  have h348 : AS P E C B E P B E C := («lemma:anglesumcommutative» B E P P E C B E C h347).2
  have h349 : AS B E Q Q E P B E P := h329
  have h350 : NC Q E P := «lemma:anglesumNC» Q E F F E P Q E P h328
  have h351 : RA E Q r := h223.1
  have h352 : RA E r r := h237
  have h353 : RA E P s := h211.1
  have h354 : RA E s s := h250
  have h355 : RA E C C := h161
  have h356 : EE E r E r := h241
  have h357 : EE E s E s := h251
  have h358 : EE r s r s := h263
  have h359 : EA Q E P r E s := ⟨r, s, r, s, h351, h353, h352, h354, h356, h357, h358, h350⟩
  have h360 : NC P E C := h43
  have h361 : EA P E C s E C := h341
  have h362 : BE B r H := h228
  have h363 : BE H s C := h211.2
  have h364 : BE r s C := «lemma:3.5b» r H C s h229 h363
  have h365 : AS Q E P P E C r E C := ⟨s, h359, h361, h364⟩
  have h366 : NC r E C := «lemma:anglesumNC» Q E P P E C r E C h365
  have h367 : RA E r Q := «lemma:ray5» E Q r h351
  have h368 : RA E C C := h161
  have h369 : EE E Q E Q := h104
  have h370 : EE E C E C := h165
  have h371 : EE Q C Q C := «cn:congruencereflexive» Q C
  have h372 : EA r E C Q E C := ⟨Q, C, Q, C, h367, h368, h275, h368, h369, h370, h371, h366⟩
  have h373 : AS Q E P P E C Q E C := «lemma:angleaddition2» Q E P P E C r E C Q E C h365 h372
  have h374 : AS Q E P B E Q B E P := («lemma:anglesumcommutative» B E Q Q E P B E P h349).2
  have h375 : NC P E C := h43
  have h376 : EA P E C F E P := «lemma:equalanglessymmetric» F E P P E C h346
  have h377 : RA E F H := h143
  have h378 : RA E P s := h211.1
  have h379 : EE E H E H := h150
  have h380 : EE E s E s := h251
  have h381 : EE H s H s := h313
  have h382 : EA F E P H E s := ⟨H, s, H, s, h377, h378, h308, h354, h379, h380, h381, h306⟩
  have h383 : NC H E s := «lemma:equalanglesNC» F E P H E s h382
  have h384 : EA H E s s E H := «lemma:ABCequalsCBA» H E s h383
  have h385 : EA F E P s E H := «lemma:equalanglestransitive» F E P H E s s E H h382 h384
  have h386 : EA P E C F E P := h41
  have h387 : EA P E C s E H := «lemma:equalanglestransitive» P E C F E P s E H h386 h385
  have h388 : EA F E Q Q E B := h70.1
  have h389 : EA Q E B F E Q := «lemma:equalanglessymmetric» F E Q Q E B h388
  have h390 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q h389
  have h391 : RA E F H := h143
  have h392 : RA E H H := h148
  have h393 : RA E Q r := h223.1
  have h394 : RA E r r := h237
  have h395 : EE E H E H := h150
  have h396 : EE E r E r := h241
  have h397 : EE H r H r := «cn:congruencereflexive» H r
  have h398 : EA F E Q H E r := ⟨H, r, H, r, h391, h393, h392, h394, h395, h396, h397, h390⟩
  have h399 : EA Q E B H E r := «lemma:equalanglestransitive» Q E B F E Q H E r h389 h398
  have h400 : NC B E Q := h276
  have h401 : EA B E Q Q E B := «lemma:ABCequalsCBA» B E Q h400
  have h402 : EA B E Q H E r := «lemma:equalanglestransitive» B E Q Q E B H E r h401 h399
  have h403 : BE s H r := «axiom:betweennesssymmetry» r H s h316
  have h404 : NC P E C := h43
  have h405 : AS P E C B E Q s E r := ⟨H, h387, h402, h403⟩
  have h406 : NC s E r := «lemma:anglesumNC» P E C B E Q s E r h405
  have h407 : RA E s s := h250
  have h408 : RA E P s := h211.1
  have h409 : RA E r r := h237
  have h410 : RA E Q r := h223.1
  have h411 : EE E s E s := h251
  have h412 : EE E r E r := h241
  have h413 : EE s r s r := «cn:congruencereflexive» s r
  have h414 : EA s E r P E Q := ⟨s, r, s, r, h407, h409, h408, h410, h411, h412, h413, h406⟩
  have h415 : NC P E Q := «lemma:equalanglesNC» s E r P E Q h414
  have h416 : EA P E Q Q E P := «lemma:ABCequalsCBA» P E Q h415
  have h417 : EA s E r Q E P := «lemma:equalanglestransitive» s E r P E Q Q E P h414 h416
  have h418 : AS P E C B E Q Q E P := «lemma:angleaddition2» P E C B E Q s E r Q E P h405 h417
  have h419 : AS Q E P Q E P B E C := «lemma:anglesumassociative2» B E Q Q E P B E P P E C B E C Q E P Q E C h349 h348 h418 h373
  have h422 : EA F A C F E P := «lemma:equalanglessymmetric» F E P F A C h66
  have h423 : EA F A B F E Q := «lemma:equalanglessymmetric» F E Q F A B h124
  have h424 : EA B A F Q E F := «lemma:equalanglesflip» F A B F E Q h423
  have h426 : NC F A B := «lemma:equalanglesNC» F E Q F A B h124
  have h427 : NC B A F := («lemma:NCorder» F A B h426).2.2.2.2
  have h428 : B = B := «cn:equalityreflexive» B
  have h429 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h428)) h130
  have h430 : RA A E H := h138
  have h431 : RA A E F := h140
  have h432 : RA A F H := «lemma:ray3» A E F H h431 h430
  have h433 : H = H := «cn:equalityreflexive» H
  have h434 : NE A H := («lemma:betweennotequal» A E H h142).2.2
  have h435 : RA A H H := «lemma:ray4» A H H (Or.inr (Or.inl h433)) h434
  have h436 : EE A B A B := «cn:congruencereflexive» A B
  have h437 : EE A H A H := «cn:congruencereflexive» A H
  have h438 : EE B H B H := h151
  have h439 : EA B A F B A H := ⟨B, H, B, H, h429, h432, h429, h435, h436, h437, h438, h427⟩
  have h441 : NC B A C := «lemma:anglesumNC» B A F F A C B A C h4
  have h442 : NC B C A := («lemma:NCorder» C A B h156).2.2.1
  have h443 : CO B C H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h227)))))
  have h444 : NE H C := («lemma:betweennotequal» r H C h229).1
  have h445 : CO B C C := Or.inr (Or.inr (Or.inl h163))
  have h446 : NC H C A := «lemma:NChelper» B C A H C h442 h443 h445 h444
  have h447 : NC H A C := («lemma:NCorder» H C A h446).2.2.2.1
  have h448 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl h163)) h157
  have h449 : RA A H H := h435
  have h450 : RA A F H := h432
  have h451 : EE A H A H := h437
  have h452 : EE A C A C := «cn:congruencereflexive» A C
  have h453 : EE H C H C := «cn:congruencereflexive» H C
  have h454 : EA H A C F A C := ⟨H, C, H, C, h449, h448, h450, h448, h451, h452, h453, h447⟩
  have h455 : EA B A F B A H := h439
  have h456 : F = F := «cn:equalityreflexive» F
  have h457 : NE A F := («lemma:betweennotequal» A E F h141).2.2
  have h458 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl h456)) h457
  have h459 : RA A F H := h432
  have h460 : RA A C C := h448
  have h461 : EE A C A C := h452
  have h462 : EE A H A H := h437
  have h463 : NC F A C := «lemma:equalanglesNC» H A C F A C h454
  have h464 : EA F A C H A C := ⟨H, C, H, C, h459, h460, h449, h460, h462, h461, h453, h463⟩
  have h465 : BE B H C := h6
  have h466 : AS B A F F A C B A C := ⟨H, h455, h464, h465⟩
  have h467 : AS Q E F F E P B A C := «lemma:anglesumrespectscongruence» B A F F A C B A C Q E F F E P h466 h424 h422
  have h468 : AS Q E F F E P Q E P := h266
  have h469 : EA B A C Q E P := «lemma:angleaddition» B A F F A C B A C Q E F F E P Q E P h466 h424 h422 h468
  have h470 : EA Q E P B A C := «lemma:equalanglessymmetric» B A C Q E P h469
  have h471 : AS B A C B A C B E C := «lemma:anglesumrespectscongruence» Q E P Q E P B E C B A C B A C h419 h470 h470
  have h472 : DA B E C B A C := «lemma:doublesum» B A C B E C h471
  exact h472

end Euclid
