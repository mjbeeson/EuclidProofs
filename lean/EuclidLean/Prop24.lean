import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray1
import EuclidLean.L_ray2
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop04
import EuclidLean.Prop05
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:24» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : AO E D F B A C) :
    LT E F B C := by
  have h6 : NC A B C := h1
  have h9 : NE A B := by
    intro h7
    have h8 : CO A B C := Or.inl h7
    exact nc_co_false h6 h8
  have h12 : NE A C := by
    intro h10
    have h11 : CO A B C := Or.inr (Or.inl h10)
    exact nc_co_false h6 h11
  have h13 : NE C A := «lemma:inequalitysymmetric» A C h12
  have h16 : NE B C := by
    intro h14
    have h15 : CO A B C := Or.inr (Or.inr (Or.inl h14))
    exact nc_co_false h6 h15
  have h17 : NE C B := «lemma:inequalitysymmetric» B C h16
  obtain ⟨P, T, Q, h18⟩ := id h5
  have h19 : RA A B P := h18.2.1
  have h20 : RA A C Q := h18.2.2.1
  have h21 : EA E D F B A T := h18.2.2.2
  have h22 : NC B A T := «lemma:equalanglesNC» E D F B A T h21
  have h25 : NE A T := by
    intro h23
    have h24 : CO B A T := Or.inr (Or.inr (Or.inl h23))
    exact nc_co_false h22 h24
  have h28 : NE A C := by
    intro h26
    have h27 : CO A B C := Or.inr (Or.inl h26)
    exact nc_co_false h6 h27
  obtain ⟨H, h29⟩ := «lemma:layoff» A T A C h25 h28
  have h30 : RA A T H := h29.1
  have h31 : EE A H A C := h29.2
  have h32 : EE A C D F := h4
  have h33 : EE A H D F := «lemma:congruencetransitive» A H A C D F h31 h32
  have h41 : NC H A B := by
    have hf : (CO H A B) → False := by
      intro h34
      have h35 : CO A T H := «lemma:rayimpliescollinear» A T H h30
      have h36 : CO H A T := («lemma:collinearorder» A T H h35).2.2.1
      have h37 : NE A H := «lemma:raystrict» A T H h30
      have h38 : NE H A := «lemma:inequalitysymmetric» A H h37
      have h39 : CO A B T := «lemma:collinear4» H A B T h34 h36 h38
      have h40 : CO B A T := («lemma:collinearorder» A B T h39).1
      exact nc_co_false h22 h40
    exact nc_of_not_co hf
  have h44 : NE H B := by
    intro h42
    have h43 : CO H A B := Or.inr (Or.inl h42)
    exact nc_co_false h41 h43
  have h45 : EE A B D E := h3
  have h46 : EA E D F B A T := h18.2.2.2
  have h47 : RA A T H := h29.1
  have h48 : B = B := «cn:equalityreflexive» B
  have h49 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h48)) h9
  have h50 : EA E D F B A H := «lemma:equalangleshelper» E D F B A T B H h46 h49 h47
  have h51 : EA B A H E D F := «lemma:equalanglessymmetric» E D F B A H h50
  have h52 : EA H A B F D E := «lemma:equalanglesflip» B A H E D F h51
  have h53 : (EE H B F E) ∧ (EA A H B D F E) ∧ (EA A B H D E F) := «proposition:04» A H D F B E h33 h45 h52
  have h54 : RA A Q C := «lemma:ray5» A C Q h20
  have h55 : RA A P B := «lemma:ray5» A B P h19
  have h56 : CO A Q C := «lemma:rayimpliescollinear» A Q C h54
  have h57 : CO A P B := «lemma:rayimpliescollinear» A P B h55
  have h70 : NC Q A P := by
    have hf : (CO Q A P) → False := by
      intro h58
      have h59 : CO A P Q := («lemma:collinearorder» Q A P h58).2.1
      have h60 : CO Q A C := («lemma:collinearorder» A Q C h56).1
      have h61 : CO Q A P := («lemma:collinearorder» A P Q h59).2.2.1
      have h62 : NE A Q := «lemma:ray2» A Q C h54
      have h63 : NE Q A := «lemma:inequalitysymmetric» A Q h62
      have h64 : CO A C P := «lemma:collinear4» Q A C P h60 h61 h63
      have h65 : CO P A B := («lemma:collinearorder» A P B h57).1
      have h66 : CO P A C := («lemma:collinearorder» A C P h64).2.2.1
      have h67 : NE A P := «lemma:raystrict» A B P h19
      have h68 : NE P A := «lemma:inequalitysymmetric» A P h67
      have h69 : CO A B C := «lemma:collinear4» P A B C h65 h66 h68
      exact nc_co_false h6 h69
    exact nc_of_not_co hf
  have h71 : TR Q A P := h70
  have h72 : BE P T Q := h18.1
  have h73 : BE Q T P := «axiom:betweennesssymmetry» P T Q h72
  obtain ⟨J, h74⟩ := «lemma:crossbar» Q A P T C B h71 h73 h54 h55
  have h75 : RA A T J := h74.1
  have h76 : BE C J B := h74.2
  have h77 : RA A T H := h29.1
  have h78 : RA A J H := «lemma:ray3» A T J H h75 h77
  have h79 : EE A C A H := «lemma:congruencesymmetric» A H A C h31
  have h98 : NC A C H := by
    have hf : (CO A C H) → False := by
      intro h80
      have h81 : CO H A C := («lemma:collinearorder» A C H h80).2.2.1
      have h82 : NE A H := «lemma:raystrict» A J H h78
      have h83 : NE H A := «lemma:inequalitysymmetric» A H h82
      have h84 : CO A J H := «lemma:rayimpliescollinear» A J H h78
      have h85 : CO H A J := («lemma:collinearorder» A J H h84).2.2.1
      have h86 : CO A C J := «lemma:collinear4» H A C J h81 h85 h83
      have h87 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
      have h88 : CO C J A := («lemma:collinearorder» A C J h86).2.1
      have h89 : NE C J := («lemma:betweennotequal» C J B h76).2.1
      have h90 : CO J B A := «lemma:collinear4» C J B A h87 h88 h89
      have h91 : CO A T J := «lemma:rayimpliescollinear» A T J h75
      have h92 : CO J A T := («lemma:collinearorder» A T J h91).2.2.1
      have h93 : CO J A B := («lemma:collinearorder» J B A h90).2.2.2.1
      have h94 : NE A J := «lemma:raystrict» A T J h75
      have h95 : NE J A := «lemma:inequalitysymmetric» A J h94
      have h96 : CO A T B := «lemma:collinear4» J A T B h92 h93 h95
      have h97 : CO B A T := («lemma:collinearorder» A T B h96).2.2.1
      exact nc_co_false h22 h97
    exact nc_of_not_co hf
  have h99 : TR A C H := h98
  have h100 : IS A C H := ⟨h99, h79⟩
  have h101 : EA A C H A H C := «proposition:05» A C H h100
  have h102 : (BE A H J) ∨ (J = H) ∨ (BE A J H) := «lemma:ray1» A J H h78
  have h265 : LT H B C B := by
    rcases h102 with h104 | h179 | h187
    · have h113 : NC C J H := by
        have hf : (CO C J H) → False := by
          intro h105
          have h106 : CO A H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h104))))
          have h107 : CO J H A := («lemma:collinearorder» A H J h106).2.2.2.2
          have h108 : CO J H C := («lemma:collinearorder» C J H h105).2.1
          have h109 : NE H J := («lemma:betweennotequal» A H J h104).1
          have h110 : NE J H := «lemma:inequalitysymmetric» H J h109
          have h111 : CO H A C := «lemma:collinear4» J H A C h107 h108 h110
          have h112 : CO A C H := («lemma:collinearorder» H A C h111).2.1
          exact nc_co_false h98 h112
        exact nc_of_not_co hf
      have h114 : TR C J H := h113
      have h115 : BE J H A := «axiom:betweennesssymmetry» A H J h104
      have h116 : AO J C H C H A := («proposition:16» C J H A h114 h115).1
      have h119 : NC H C J := by
        have hf : (CO H C J) → False := by
          intro h117
          have h118 : CO C J H := («lemma:collinearorder» H C J h117).2.1
          exact nc_co_false h113 h118
        exact nc_of_not_co hf
      have h120 : EA H C J J C H := «lemma:ABCequalsCBA» H C J h119
      have h121 : AO H C J C H A := «lemma:angleorderrespectscongruence2» J C H C H A H C J h116 h120
      have h124 : NC A H C := by
        have hf : (CO A H C) → False := by
          intro h122
          have h123 : CO A C H := («lemma:collinearorder» A H C h122).2.2.2.1
          exact nc_co_false h98 h123
        exact nc_of_not_co hf
      have h125 : EA A H C C H A := «lemma:ABCequalsCBA» A H C h124
      have h126 : AO H C J A H C := «lemma:angleorderrespectscongruence» H C J C H A A H C h121 h125
      have h127 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl h48)) h44
      have h128 : BE C J B := h74.2
      have h129 : C = C := «cn:equalityreflexive» C
      have h132 : NC C H J := by
        have hf : (CO C H J) → False := by
          intro h130
          have h131 : CO C J H := («lemma:collinearorder» C H J h130).2.2.2.1
          exact nc_co_false h113 h131
        exact nc_of_not_co hf
      have h135 : NE C H := by
        intro h133
        have h134 : CO C H J := Or.inl h133
        exact nc_co_false h132 h134
      have h136 : NE H C := «lemma:inequalitysymmetric» C H h135
      have h137 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl h129)) h136
      have h138 : EA C H J C H J := «lemma:equalanglesreflexive» C H J h132
      have h139 : NE C J := («lemma:angledistinct» H C J J C H h120).2.1
      have h140 : NE C H := («lemma:angledistinct» C H J C H J h138).1
      have h141 : AO C H J C H B := ⟨C, J, B, h128, h137, h127, h138⟩
      have h145 : NC C A H := by
        have hf : (CO C A H) → False := by
          intro h142
          have h143 : CO A C H := («lemma:collinearorder» C A H h142).1
          have h144 : NC A C H := h98
          exact nc_co_false h144 h143
        exact nc_of_not_co hf
      have h146 : TR C A H := h145
      have h147 : AO A C H C H J := («proposition:16» C A H J h146 h104).1
      have h148 : AO H C J A H C := h126
      have h149 : EA A C H A H C := h101
      have h150 : AO H C J A C H := «lemma:angleorderrespectscongruence» H C J A H C A C H h148 h149
      have h151 : AO A C H C H J := h147
      have h152 : AO H C J C H J := «lemma:angleordertransitive» H C J A C H C H J h150 h151
      have h153 : AO C H J C H B := h141
      have h154 : AO H C J C H B := «lemma:angleordertransitive» H C J C H J C H B h152 h153
      have h155 : H = H := «cn:equalityreflexive» H
      have h156 : RA C H H := «lemma:ray4» C H H (Or.inr (Or.inl h155)) h140
      have h157 : RA C J B := «lemma:ray4» C B J (Or.inr (Or.inr (h128))) h139
      have h158 : EA H C J H C J := «lemma:equalanglesreflexive» H C J h119
      have h159 : EA H C J H C B := «lemma:equalangleshelper» H C J H C J H B h158 h156 h157
      have h160 : EA H C B H C J := «lemma:equalanglessymmetric» H C J H C B h159
      have h161 : AO H C B C H B := «lemma:angleorderrespectscongruence2» H C J C H B H C B h154 h160
      have h169 : NC B H C := by
        have hf : (CO B H C) → False := by
          intro h162
          have h163 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h128))))
          have h164 : CO B C H := («lemma:collinearorder» B H C h162).2.2.2.1
          have h165 : CO B C J := («lemma:collinearorder» C J B h163).2.2.1
          have h166 : NE C B := («lemma:betweennotequal» C J B h128).2.2
          have h167 : NE B C := «lemma:inequalitysymmetric» C B h166
          have h168 : CO C H J := «lemma:collinear4» B C H J h164 h165 h167
          exact nc_co_false h132 h168
        exact nc_of_not_co hf
      have h170 : TR B H C := h169
      have h171 : EA B H C C H B := «lemma:ABCequalsCBA» B H C h169
      have h172 : AO H C B B H C := «lemma:angleorderrespectscongruence» H C B C H B B H C h161 h171
      have h173 : LT B H B C := «proposition:19» B H C h170 h172
      have h174 : EE B H H B := «cn:equalityreverse» B H
      have h175 : LT H B B C := «lemma:lessthancongruence2» B H B C H B h173 h174
      have h176 : EE B C C B := «cn:equalityreverse» B C
      have h177 : LT H B C B := «lemma:lessthancongruence» H B B C C B h175 h176
      exact h177
    · have h180 : BE C H B := by subst h179; exact h76
      have h181 : BE B H C := «axiom:betweennesssymmetry» C H B h180
      have h182 : EE B H H B := «cn:equalityreverse» B H
      have h183 : LT H B B C := ⟨H, h181, h182⟩
      have h184 : EE B C C B := «cn:equalityreverse» B C
      have h185 : LT H B C B := «lemma:lessthancongruence» H B B C C B h183 h184
      exact h185
    · have h188 : BE H J A := «axiom:betweennesssymmetry» A J H h187
      have h197 : NC C J H := by
        have hf : (CO C J H) → False := by
          intro h189
          have h190 : CO A H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h187)))))
          have h191 : CO J H A := («lemma:collinearorder» A H J h190).2.2.2.2
          have h192 : CO J H C := («lemma:collinearorder» C J H h189).2.1
          have h193 : NE H J := («lemma:betweennotequal» H J A h188).2.1
          have h194 : NE J H := «lemma:inequalitysymmetric» H J h193
          have h195 : CO H A C := «lemma:collinear4» J H A C h191 h192 h194
          have h196 : CO A C H := («lemma:collinearorder» H A C h195).2.1
          exact nc_co_false h98 h196
        exact nc_of_not_co hf
      have h207 : NC H C B := by
        have hf : (CO H C B) → False := by
          intro h198
          have h199 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
          have h200 : CO B C J := («lemma:collinearorder» C J B h199).2.2.1
          have h201 : CO B C H := («lemma:collinearorder» H C B h198).2.2.2.2
          have h202 : NE C B := («lemma:betweennotequal» C J B h76).2.2
          have h203 : NE B C := «lemma:inequalitysymmetric» C B h202
          have h204 : CO C H J := «lemma:collinear4» B C H J h201 h200 h203
          have h205 : CO C J H := («lemma:collinearorder» C H J h204).2.2.2.1
          have h206 : NC C J H := h197
          exact nc_co_false h206 h205
        exact nc_of_not_co hf
      have h208 : H = H := «cn:equalityreflexive» H
      have h209 : A = A := «cn:equalityreflexive» A
      have h213 : NE C H := by
        intro h210
        have h211 : CO C H B := Or.inl h210
        have h212 : CO H C B := («lemma:collinearorder» C H B h211).1
        exact nc_co_false h207 h212
      have h214 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h209)) h13
      have h215 : EA H C B H C B := «lemma:equalanglesreflexive» H C B h207
      have h216 : RA C B J := «lemma:ray4» C J B (Or.inl h76) h17
      have h217 : RA C H H := «lemma:ray4» C H H (Or.inr (Or.inl h208)) h213
      have h218 : EA H C B H C J := «lemma:equalangleshelper» H C B H C B H J h215 h217 h216
      have h219 : BE H J A := «axiom:betweennesssymmetry» A J H h187
      have h220 : AO H C B H C A := ⟨H, J, A, h219, h217, h214, h218⟩
      have h223 : NC B C H := by
        have hf : (CO B C H) → False := by
          intro h221
          have h222 : CO H C B := («lemma:collinearorder» B C H h221).2.2.2.2
          exact nc_co_false h207 h222
        exact nc_of_not_co hf
      have h224 : EA B C H H C B := «lemma:ABCequalsCBA» B C H h223
      have h225 : AO B C H H C A := «lemma:angleorderrespectscongruence2» H C B H C A B C H h220 h224
      have h226 : NC A C H := h98
      have h227 : EA A C H H C A := «lemma:ABCequalsCBA» A C H h226
      have h228 : AO B C H A C H := «lemma:angleorderrespectscongruence» B C H H C A A C H h225 h227
      have h229 : EA A C H A H C := h101
      have h230 : EA A H C A C H := «lemma:equalanglessymmetric» A C H A H C h229
      have h231 : AO B C H A H C := «lemma:angleorderrespectscongruence» B C H A C H A H C h228 h230
      have h234 : NC A H C := by
        have hf : (CO A H C) → False := by
          intro h232
          have h233 : CO A C H := («lemma:collinearorder» A H C h232).2.2.2.1
          exact nc_co_false h98 h233
        exact nc_of_not_co hf
      have h235 : EA A H C C H A := «lemma:ABCequalsCBA» A H C h234
      have h236 : C = C := «cn:equalityreflexive» C
      have h237 : B = B := «cn:equalityreflexive» B
      have h238 : NE H B := («lemma:angledistinct» H C B H C J h218).2.2.1
      have h239 : NE H C := («lemma:angledistinct» H C B H C J h218).1
      have h240 : NE H A := («lemma:angledistinct» H A B F D E h52).1
      have h241 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl h236)) h239
      have h242 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl h237)) h238
      have h243 : RA H A J := «lemma:ray4» H J A (Or.inl h219) h240
      have h244 : EA A H C C H J := «lemma:equalangleshelper» A H C C H A C J h235 h241 h243
      have h245 : BE C J B := h74.2
      have h246 : AO A H C C H B := ⟨C, J, B, h245, h241, h242, h244⟩
      have h249 : NC B H C := by
        have hf : (CO B H C) → False := by
          intro h247
          have h248 : CO H C B := («lemma:collinearorder» B H C h247).2.1
          exact nc_co_false h207 h248
        exact nc_of_not_co hf
      have h250 : EA B H C C H B := «lemma:ABCequalsCBA» B H C h249
      have h251 : AO A H C B H C := «lemma:angleorderrespectscongruence» A H C C H B B H C h246 h250
      have h252 : AO B C H B H C := «lemma:angleordertransitive» B C H A H C B H C h231 h251
      have h255 : NC H C B := by
        have hf : (CO H C B) → False := by
          intro h253
          have h254 : CO B H C := («lemma:collinearorder» H C B h253).2.2.1
          exact nc_co_false h249 h254
        exact nc_of_not_co hf
      have h256 : EA H C B B C H := «lemma:ABCequalsCBA» H C B h255
      have h257 : AO H C B B H C := «lemma:angleorderrespectscongruence2» B C H B H C H C B h252 h256
      have h258 : TR B H C := h249
      have h259 : LT B H B C := «proposition:19» B H C h258 h257
      have h260 : EE B H H B := «cn:equalityreverse» B H
      have h261 : LT H B B C := «lemma:lessthancongruence2» B H B C H B h259 h260
      have h262 : EE B C C B := «cn:equalityreverse» B C
      have h263 : LT H B C B := «lemma:lessthancongruence» H B B C C B h261 h262
      exact h263
  have h266 : EE H B F E := h53.1
  have h267 : EE F E E F := «cn:equalityreverse» F E
  have h268 : EE H B E F := «lemma:congruencetransitive» H B F E E F h266 h267
  have h269 : LT E F C B := «lemma:lessthancongruence2» H B C B E F h265 h268
  have h270 : EE C B B C := «cn:equalityreverse» C B
  have h271 : LT E F B C := «lemma:lessthancongruence» E F C B B C h269 h270
  exact h271

end Euclid
