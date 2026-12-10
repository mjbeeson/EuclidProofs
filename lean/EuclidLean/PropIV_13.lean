import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_IV_12A
import EuclidLean.L_IV_13A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop08
import EuclidLean.Prop10
import EuclidLean.Prop26B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.13» (A B C D E : 𝕄) (h1 : EE A B B C) (h2 : EE B C C D) (h3 : EE C D D E) (h4 : EE D E E A) (h5 : EA E A B A B C) (h6 : EA A B C B C D) (h7 : EA B C D C D E) (h8 : EA C D E D E A) (h9 : SS A D B C) (h10 : SS E B D C) :
    ∃ J X U V W Y Z, (CI J X X U) ∧ (TA A B J U) ∧ (TA B C J V) ∧ (TA C D J W) ∧ (TA D E J Y) ∧ (TA E A J Z) ∧ (BE A U B) ∧ (BE B V C) ∧ (BE C W D) ∧ (BE D Y E) ∧ (BE E Z A) := by
  obtain ⟨X, h11⟩ := «lemma:IV.13A» A B C D E h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h12 : NE X B := h11.1
  have h13 : EE X B X A := h11.2.1
  have h14 : EE X B X C := h11.2.2.1
  have h15 : EE X B X D := h11.2.2.2.1
  have h16 : EE X B X E := h11.2.2.2.2
  have h17 : NE X A := «axiom:nocollapse» X B X A h12 h13
  obtain ⟨K, h18⟩ := «postulate:Euclid3» X A h17
  have h19 : EE X A X A := «cn:congruencereflexive» X A
  have h20 : ON A K := ⟨X, A, X, h18, h19, h17⟩
  have h21 : ON B K := ⟨X, A, X, h18, h13, h17⟩
  have h22 : EE X C X B := «lemma:congruencesymmetric» X B X C h14
  have h23 : EE X C X A := «lemma:congruencetransitive» X C X B X A h22 h13
  have h24 : ON C K := ⟨X, A, X, h18, h23, h17⟩
  have h25 : EE X D X B := «lemma:congruencesymmetric» X B X D h15
  have h26 : EE X D X A := «lemma:congruencetransitive» X D X B X A h25 h13
  have h27 : ON D K := ⟨X, A, X, h18, h26, h17⟩
  have h28 : EE X E X B := «lemma:congruencesymmetric» X B X E h16
  have h29 : EE X E X A := «lemma:congruencetransitive» X E X B X A h28 h13
  have h30 : ON E K := ⟨X, A, X, h18, h29, h17⟩
  have h31 : NC A B C := «lemma:equalanglesNC» E A B A B C h5
  have h32 : NC B C D := «lemma:equalanglesNC» A B C B C D h6
  have h33 : NC C D E := «lemma:equalanglesNC» B C D C D E h7
  have h34 : NC D E A := «lemma:equalanglesNC» C D E D E A h8
  have h35 : EA A B C E A B := «lemma:equalanglessymmetric» E A B A B C h5
  have h36 : NC E A B := «lemma:equalanglesNC» A B C E A B h35
  have h37 : EE B C A B := «lemma:congruencesymmetric» A B B C h1
  have h38 : EE A B C D := «lemma:congruencetransitive» A B B C C D h1 h2
  have h39 : EE C D A B := «lemma:congruencesymmetric» A B C D h38
  have h40 : EE A B D E := «lemma:congruencetransitive» A B C D D E h38 h3
  have h41 : EE D E A B := «lemma:congruencesymmetric» A B D E h40
  have h42 : EE A B E A := «lemma:congruencetransitive» A B D E E A h40 h4
  have h43 : EE E A A B := «lemma:congruencesymmetric» A B E A h42
  have h44 : EE X A X B := «lemma:congruencesymmetric» X B X A h13
  have h45 : EE X C X D := «lemma:congruencetransitive» X C X B X D h22 h15
  have h46 : EE X D X E := «lemma:congruencetransitive» X D X B X E h25 h16
  have h47 : EE X E X A := «lemma:congruencetransitive» X E X A X A h29 h19
  have h48 : EE A B B C := h1
  have h49 : EE B A B C := («lemma:congruenceflip» A B B C h48).2.1
  have h50 : NC A B C := h31
  have h51 : (OS A X B C) ∧ (NC A X B) := «lemma:IV.12A» K X X A A B C h18 h20 h21 h24 h49 h50
  have h52 : NC A X B := h51.2
  have h53 : EE B C A B := h37
  have h54 : EE A B C D := h38
  have h55 : EE C B C D := («lemma:congruenceflip» B C C D h2).2.1
  have h56 : NC B C D := h32
  have h57 : (OS B X C D) ∧ (NC B X C) := «lemma:IV.12A» K X X A B C D h18 h21 h24 h27 h55 h56
  have h58 : NC B X C := h57.2
  have h59 : EE C D A B := h39
  have h60 : EE A B D E := h40
  have h61 : EE D C D E := («lemma:congruenceflip» C D D E h3).2.1
  have h62 : NC C D E := h33
  have h63 : (OS C X D E) ∧ (NC C X D) := «lemma:IV.12A» K X X A C D E h18 h24 h27 h30 h61 h62
  have h64 : NC C X D := h63.2
  have h65 : EE D E A B := h41
  have h66 : EE A B E A := h42
  have h67 : EE E D E A := («lemma:congruenceflip» D E E A h4).2.1
  have h68 : NC D E A := h34
  have h69 : (OS D X E A) ∧ (NC D X E) := «lemma:IV.12A» K X X A D E A h18 h27 h30 h20 h67 h68
  have h70 : NC D X E := h69.2
  have h71 : EE E A A B := h43
  have h72 : EE A E A B := («lemma:congruenceflip» E A A B h71).2.1
  have h73 : NC E A B := h36
  have h74 : (OS E X A B) ∧ (NC E X A) := «lemma:IV.12A» K X X A E A B h18 h30 h20 h21 h72 h73
  have h75 : NC E X A := h74.2
  have h76 : NE A B := («lemma:NCdistinct» A B C h50).1
  obtain ⟨U, h77⟩ := «proposition:10» A B h76
  have h78 : BE A U B := h77.1
  have h79 : EE U A U B := h77.2
  have h80 : NC A B X := («lemma:NCorder» A X B h52).2.2.2.1
  have h81 : A = A := «cn:equalityreflexive» A
  have h82 : CO A B A := Or.inr (Or.inl h81)
  have h83 : CO A U B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h78))))
  have h84 : CO A B U := («lemma:collinearorder» A U B h83).2.2.2.1
  have h85 : NE A U := («lemma:betweennotequal» A U B h78).2.1
  have h86 : NC A U X := «lemma:NChelper» A B X A U h80 h82 h84 h85
  have h87 : NE U X := («lemma:NCdistinct» A U X h86).2.1
  have h88 : EE A U B U := («lemma:congruenceflip» U A U B h79).1
  have h89 : EE X A X B := h44
  have h90 : EE A X B X := («lemma:congruenceflip» X A X B h89).1
  have h91 : RR A U X := ⟨B, h78, h88, h90, h87⟩
  have h92 : NE B C := («lemma:NCdistinct» B C D h56).1
  obtain ⟨V, h93⟩ := «proposition:10» B C h92
  have h94 : BE B V C := h93.1
  have h95 : EE V B V C := h93.2
  have h96 : NC B C X := («lemma:NCorder» B X C h58).2.2.2.1
  have h97 : B = B := «cn:equalityreflexive» B
  have h98 : CO B C B := Or.inr (Or.inl h97)
  have h99 : CO B V C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h94))))
  have h100 : CO B C V := («lemma:collinearorder» B V C h99).2.2.2.1
  have h101 : NE B V := («lemma:betweennotequal» B V C h94).2.1
  have h102 : NC B V X := «lemma:NChelper» B C X B V h96 h98 h100 h101
  have h103 : NE V X := («lemma:NCdistinct» B V X h102).2.1
  have h104 : EE B V C V := («lemma:congruenceflip» V B V C h95).1
  have h105 : EE X B X C := h11.2.2.1
  have h106 : EE B X C X := («lemma:congruenceflip» X B X C h105).1
  have h107 : RR B V X := ⟨C, h94, h104, h106, h103⟩
  have h108 : NE C D := («lemma:NCdistinct» C D E h62).1
  obtain ⟨W, h109⟩ := «proposition:10» C D h108
  have h110 : BE C W D := h109.1
  have h111 : EE W C W D := h109.2
  have h112 : NC C D X := («lemma:NCorder» C X D h64).2.2.2.1
  have h113 : C = C := «cn:equalityreflexive» C
  have h114 : CO C D C := Or.inr (Or.inl h113)
  have h115 : CO C W D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h110))))
  have h116 : CO C D W := («lemma:collinearorder» C W D h115).2.2.2.1
  have h117 : NE C W := («lemma:betweennotequal» C W D h110).2.1
  have h118 : NC C W X := «lemma:NChelper» C D X C W h112 h114 h116 h117
  have h119 : NE W X := («lemma:NCdistinct» C W X h118).2.1
  have h120 : EE C W D W := («lemma:congruenceflip» W C W D h111).1
  have h121 : EE X C X D := h45
  have h122 : EE C X D X := («lemma:congruenceflip» X C X D h121).1
  have h123 : RR C W X := ⟨D, h110, h120, h122, h119⟩
  have h124 : NE D E := («lemma:NCdistinct» D E A h68).1
  obtain ⟨Y, h125⟩ := «proposition:10» D E h124
  have h126 : BE D Y E := h125.1
  have h127 : EE Y D Y E := h125.2
  have h128 : NC D E X := («lemma:NCorder» D X E h70).2.2.2.1
  have h129 : D = D := «cn:equalityreflexive» D
  have h130 : CO D E D := Or.inr (Or.inl h129)
  have h131 : CO D Y E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h126))))
  have h132 : CO D E Y := («lemma:collinearorder» D Y E h131).2.2.2.1
  have h133 : NE D Y := («lemma:betweennotequal» D Y E h126).2.1
  have h134 : NC D Y X := «lemma:NChelper» D E X D Y h128 h130 h132 h133
  have h135 : NE Y X := («lemma:NCdistinct» D Y X h134).2.1
  have h136 : EE D Y E Y := («lemma:congruenceflip» Y D Y E h127).1
  have h137 : EE X D X E := h46
  have h138 : EE D X E X := («lemma:congruenceflip» X D X E h137).1
  have h139 : RR D Y X := ⟨E, h126, h136, h138, h135⟩
  have h140 : NE E A := («lemma:NCdistinct» E A B h73).1
  obtain ⟨Z, h141⟩ := «proposition:10» E A h140
  have h142 : BE E Z A := h141.1
  have h143 : EE Z E Z A := h141.2
  have h144 : NC E A X := («lemma:NCorder» E X A h75).2.2.2.1
  have h145 : E = E := «cn:equalityreflexive» E
  have h146 : CO E A E := Or.inr (Or.inl h145)
  have h147 : CO E Z A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h142))))
  have h148 : CO E A Z := («lemma:collinearorder» E Z A h147).2.2.2.1
  have h149 : NE E Z := («lemma:betweennotequal» E Z A h142).2.1
  have h150 : NC E Z X := «lemma:NChelper» E A X E Z h144 h146 h148 h149
  have h151 : NE Z X := («lemma:NCdistinct» E Z X h150).2.1
  have h152 : EE E Z A Z := («lemma:congruenceflip» Z E Z A h143).1
  have h153 : EE X E X A := h29
  have h154 : EE E X A X := («lemma:congruenceflip» X E X A h153).1
  have h155 : RR E Z X := ⟨A, h142, h152, h154, h151⟩
  have h156 : NC X A B := («lemma:NCorder» A X B h52).1
  have h157 : TR X A B := h156
  have h158 : NC A U X := «lemma:rightangleNC» A U X h91
  have h159 : NC X A U := («lemma:NCorder» A U X h158).2.2.1
  have h160 : TR X A U := h159
  have h161 : NE A X := («lemma:NCdistinct» A X B h52).1
  have h162 : X = X := «cn:equalityreflexive» X
  have h163 : (BE A X X) ∨ (X = X) ∨ (BE A X X) := Or.inr (Or.inl h162)
  have h164 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl h162)) h161
  have h165 : (BE A U B) ∨ (U = B) ∨ (BE A B U) := Or.inl h78
  have h166 : RA A B U := «lemma:ray4» A U B (Or.inl h78) h76
  have h167 : NC X B C := («lemma:NCorder» B X C h58).1
  have h168 : TR X B C := h167
  have h169 : EE X B X A := h11.2.1
  have h170 : EE X C X B := h22
  have h171 : EE B C A B := h37
  have h172 : (EA B X C A X B) ∧ (EA C B X B A X) ∧ (EA X C B X B A) := «proposition:08» X B C X A B h168 h157 h169 h170 h171
  have h173 : EA C B X B A X := h172.2.1
  have h174 : NC C B X := («lemma:NCorder» B C X h96).1
  have h175 : EA X B C C B X := «lemma:ABCequalsCBA» X B C h167
  have h176 : EA X B C B A X := «lemma:equalanglestransitive» X B C C B X B A X h175 h173
  have h177 : NC B A X := («lemma:NCorder» A B X h80).1
  have h178 : EA B A X X A B := «lemma:ABCequalsCBA» B A X h177
  have h179 : EA X B C X A B := «lemma:equalanglestransitive» X B C B A X X A B h176 h178
  have h180 : EA X B C X A U := «lemma:equalangleshelper» X B C X A B X U h179 h164 h166
  have h181 : EA X A U X B C := «lemma:equalanglessymmetric» X B C X A U h180
  have h182 : NE B X := («lemma:NCdistinct» B X C h58).1
  have h183 : (BE B X X) ∨ (X = X) ∨ (BE B X X) := Or.inr (Or.inl h162)
  have h184 : RA B X X := «lemma:ray4» B X X (Or.inr (Or.inl h162)) h182
  have h185 : (BE B V C) ∨ (V = C) ∨ (BE B C V) := Or.inl h94
  have h186 : RA B C V := «lemma:ray4» B V C (Or.inl h94) h92
  have h187 : EA X A U X B V := «lemma:equalangleshelper» X A U X B C X V h181 h184 h186
  have h188 : EA X B V X A U := «lemma:equalanglessymmetric» X A U X B V h187
  have h189 : NC B V X := «lemma:rightangleNC» B V X h107
  have h190 : NC X B V := («lemma:NCorder» B V X h189).2.2.1
  have h191 : TR X B V := h190
  have h192 : EA B V X A U X := «lemma:Euclid4» B V X A U X h107 h91
  have h193 : (EE B V A U) ∧ (EE X V X U) ∧ (EA B X V A X U) := «proposition:26B» X B V X A U h191 h160 h188 h192 h169
  have h194 : EE X V X U := h193.2.1
  have h195 : NC X C D := («lemma:NCorder» C X D h64).1
  have h196 : TR X C D := h195
  have h197 : EE X C X A := h23
  have h198 : EE X D X B := h25
  have h199 : EE C D A B := h39
  have h200 : (EA C X D A X B) ∧ (EA D C X B A X) ∧ (EA X D C X B A) := «proposition:08» X C D X A B h196 h157 h197 h198 h199
  have h201 : EA D C X B A X := h200.2.1
  have h202 : NC D C X := («lemma:NCorder» C D X h112).1
  have h203 : EA X C D D C X := «lemma:ABCequalsCBA» X C D h195
  have h204 : EA X C D B A X := «lemma:equalanglestransitive» X C D D C X B A X h203 h201
  have h205 : NC B A X := («lemma:NCorder» A B X h80).1
  have h206 : EA B A X X A B := «lemma:ABCequalsCBA» B A X h205
  have h207 : EA X C D X A B := «lemma:equalanglestransitive» X C D B A X X A B h204 h206
  have h208 : EA X C D X A U := «lemma:equalangleshelper» X C D X A B X U h207 h164 h166
  have h209 : EA X A U X C D := «lemma:equalanglessymmetric» X C D X A U h208
  have h210 : NE C X := («lemma:NCdistinct» C X D h64).1
  have h211 : (BE C X X) ∨ (X = X) ∨ (BE C X X) := Or.inr (Or.inl h162)
  have h212 : RA C X X := «lemma:ray4» C X X (Or.inr (Or.inl h162)) h210
  have h213 : (BE C W D) ∨ (W = D) ∨ (BE C D W) := Or.inl h110
  have h214 : RA C D W := «lemma:ray4» C W D (Or.inl h110) h108
  have h215 : EA X A U X C W := «lemma:equalangleshelper» X A U X C D X W h209 h212 h214
  have h216 : EA X C W X A U := «lemma:equalanglessymmetric» X A U X C W h215
  have h217 : NC C W X := «lemma:rightangleNC» C W X h123
  have h218 : NC X C W := («lemma:NCorder» C W X h217).2.2.1
  have h219 : TR X C W := h218
  have h220 : EA C W X A U X := «lemma:Euclid4» C W X A U X h123 h91
  have h221 : (EE C W A U) ∧ (EE X W X U) ∧ (EA C X W A X U) := «proposition:26B» X C W X A U h219 h160 h216 h220 h197
  have h222 : EE X W X U := h221.2.1
  have h223 : NC X D E := («lemma:NCorder» D X E h70).1
  have h224 : TR X D E := h223
  have h225 : EE X D X A := h26
  have h226 : EE X E X B := h28
  have h227 : EE D E A B := h41
  have h228 : (EA D X E A X B) ∧ (EA E D X B A X) ∧ (EA X E D X B A) := «proposition:08» X D E X A B h224 h157 h225 h226 h227
  have h229 : EA E D X B A X := h228.2.1
  have h230 : NC E D X := («lemma:NCorder» D E X h128).1
  have h231 : EA X D E E D X := «lemma:ABCequalsCBA» X D E h223
  have h232 : EA X D E B A X := «lemma:equalanglestransitive» X D E E D X B A X h231 h229
  have h233 : NC B A X := («lemma:NCorder» A B X h80).1
  have h234 : EA B A X X A B := «lemma:ABCequalsCBA» B A X h233
  have h235 : EA X D E X A B := «lemma:equalanglestransitive» X D E B A X X A B h232 h234
  have h236 : EA X D E X A U := «lemma:equalangleshelper» X D E X A B X U h235 h164 h166
  have h237 : EA X A U X D E := «lemma:equalanglessymmetric» X D E X A U h236
  have h238 : NE D X := («lemma:NCdistinct» D X E h70).1
  have h239 : (BE D X X) ∨ (X = X) ∨ (BE D X X) := Or.inr (Or.inl h162)
  have h240 : RA D X X := «lemma:ray4» D X X (Or.inr (Or.inl h162)) h238
  have h241 : (BE D Y E) ∨ (Y = E) ∨ (BE D E Y) := Or.inl h126
  have h242 : RA D E Y := «lemma:ray4» D Y E (Or.inl h126) h124
  have h243 : EA X A U X D Y := «lemma:equalangleshelper» X A U X D E X Y h237 h240 h242
  have h244 : EA X D Y X A U := «lemma:equalanglessymmetric» X A U X D Y h243
  have h245 : NC D Y X := «lemma:rightangleNC» D Y X h139
  have h246 : NC X D Y := («lemma:NCorder» D Y X h245).2.2.1
  have h247 : TR X D Y := h246
  have h248 : EA D Y X A U X := «lemma:Euclid4» D Y X A U X h139 h91
  have h249 : (EE D Y A U) ∧ (EE X Y X U) ∧ (EA D X Y A X U) := «proposition:26B» X D Y X A U h247 h160 h244 h248 h225
  have h250 : EE X Y X U := h249.2.1
  have h251 : NC X E A := («lemma:NCorder» E X A h75).1
  have h252 : TR X E A := h251
  have h253 : EE X E X A := h29
  have h254 : EE X A X B := h44
  have h255 : EE E A A B := h43
  have h256 : (EA E X A A X B) ∧ (EA A E X B A X) ∧ (EA X A E X B A) := «proposition:08» X E A X A B h252 h157 h253 h254 h255
  have h257 : EA A E X B A X := h256.2.1
  have h258 : NC A E X := («lemma:NCorder» E A X h144).1
  have h259 : EA X E A A E X := «lemma:ABCequalsCBA» X E A h251
  have h260 : EA X E A B A X := «lemma:equalanglestransitive» X E A A E X B A X h259 h257
  have h261 : NC B A X := («lemma:NCorder» A B X h80).1
  have h262 : EA B A X X A B := «lemma:ABCequalsCBA» B A X h261
  have h263 : EA X E A X A B := «lemma:equalanglestransitive» X E A B A X X A B h260 h262
  have h264 : EA X E A X A U := «lemma:equalangleshelper» X E A X A B X U h263 h164 h166
  have h265 : EA X A U X E A := «lemma:equalanglessymmetric» X E A X A U h264
  have h266 : NE E X := («lemma:NCdistinct» E X A h75).1
  have h267 : (BE E X X) ∨ (X = X) ∨ (BE E X X) := Or.inr (Or.inl h162)
  have h268 : RA E X X := «lemma:ray4» E X X (Or.inr (Or.inl h162)) h266
  have h269 : (BE E Z A) ∨ (Z = A) ∨ (BE E A Z) := Or.inl h142
  have h270 : RA E A Z := «lemma:ray4» E Z A (Or.inl h142) h140
  have h271 : EA X A U X E Z := «lemma:equalangleshelper» X A U X E A X Z h265 h268 h270
  have h272 : EA X E Z X A U := «lemma:equalanglessymmetric» X A U X E Z h271
  have h273 : NC E Z X := «lemma:rightangleNC» E Z X h155
  have h274 : NC X E Z := («lemma:NCorder» E Z X h273).2.2.1
  have h275 : TR X E Z := h274
  have h276 : EA E Z X A U X := «lemma:Euclid4» E Z X A U X h155 h91
  have h277 : (EE E Z A U) ∧ (EE X Z X U) ∧ (EA E X Z A X U) := «proposition:26B» X E Z X A U h275 h160 h272 h276 h253
  have h278 : EE X Z X U := h277.2.1
  have h279 : NE X U := «lemma:inequalitysymmetric» U X h87
  obtain ⟨J, h280⟩ := «postulate:Euclid3» X U h279
  have h281 : EE X U X U := «cn:congruencereflexive» X U
  have h282 : ON U J := ⟨X, U, X, h280, h281, h279⟩
  have h283 : TA A B J U := «lemma:III.16C» J X X U U A B h280 h282 h78 h91
  have h284 : ON V J := ⟨X, U, X, h280, h194, h279⟩
  have h285 : TA B C J V := «lemma:III.16C» J X X U V B C h280 h284 h94 h107
  have h286 : ON W J := ⟨X, U, X, h280, h222, h279⟩
  have h287 : TA C D J W := «lemma:III.16C» J X X U W C D h280 h286 h110 h123
  have h288 : ON Y J := ⟨X, U, X, h280, h250, h279⟩
  have h289 : TA D E J Y := «lemma:III.16C» J X X U Y D E h280 h288 h126 h139
  have h290 : ON Z J := ⟨X, U, X, h280, h278, h279⟩
  have h291 : TA E A J Z := «lemma:III.16C» J X X U Z E A h280 h290 h142 h155
  have h292 : (CI J X X U) ∧ (TA A B J U) ∧ (TA B C J V) ∧ (TA C D J W) ∧ (TA D E J Y) ∧ (TA E A J Z) ∧ (BE A U B) ∧ (BE B V C) ∧ (BE C W D) ∧ (BE D Y E) ∧ (BE E Z A) := ⟨h280, h283, h285, h287, h289, h291, h78, h94, h110, h126, h142⟩
  exact ⟨J, X, U, V, W, Y, Z, h292⟩

end Euclid
