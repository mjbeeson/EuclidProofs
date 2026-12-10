import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.Prop15

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:16» (A B C D : 𝕄) (h1 : TR A B C) (h2 : BE B C D) :
    (AO B A C A C D) ∧ (AO C B A A C D) := by
  have h3 : NC A B C := h1
  have h6 : NE A C := by
    intro h4
    have h5 : CO A B C := Or.inr (Or.inl h4)
    exact nc_co_false h3 h5
  have h9 : NE B C := by
    intro h7
    have h8 : CO A B C := Or.inr (Or.inr (Or.inl h7))
    exact nc_co_false h3 h8
  have h10 : NE C B := «lemma:inequalitysymmetric» B C h9
  obtain ⟨E, h11⟩ := «proposition:10» A C h6
  have h12 : BE A E C := h11.1
  have h16 : NE B E := by
    intro h13
    have h14 : BE A B C := by subst h13; exact h12
    have h15 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
    exact nc_co_false h3 h15
  have h17 : NE E B := «lemma:inequalitysymmetric» B E h16
  obtain ⟨F, h18⟩ := «lemma:extension» B E E B h16 h17
  have h19 : EE E F E B := h18.2
  have h23 : NE A C := by
    intro h20
    have h21 : CO A B C := Or.inr (Or.inl h20)
    have h22 : NC A B C := h3
    exact nc_co_false h22 h21
  have h24 : NE C A := «lemma:inequalitysymmetric» A C h23
  have h25 : NE E C := («lemma:betweennotequal» A E C h12).1
  obtain ⟨G, h26⟩ := «lemma:extension» A C E C h23 h25
  have h34 : NC B E A := by
    have hf : (CO B E A) → False := by
      intro h27
      have h28 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
      have h29 : CO E A B := («lemma:collinearorder» B E A h27).2.1
      have h30 : CO E A C := («lemma:collinearorder» A E C h28).1
      have h31 : NE A E := («lemma:betweennotequal» A E C h12).2.1
      have h32 : NE E A := «lemma:inequalitysymmetric» A E h31
      have h33 : CO A B C := «lemma:collinear4» E A B C h29 h30 h32
      exact nc_co_false h3 h33
    exact nc_of_not_co hf
  have h35 : BE A E C := h11.1
  have h36 : BE B E F := h18.1
  have h37 : EA B E A C E F := («proposition:15» B E F A C h36 h35 h34).1
  have h40 : NC A E B := by
    have hf : (CO A E B) → False := by
      intro h38
      have h39 : CO B E A := («lemma:collinearorder» A E B h38).2.2.2.2
      exact nc_co_false h34 h39
    exact nc_of_not_co hf
  have h41 : EA A E B B E A := «lemma:ABCequalsCBA» A E B h40
  have h42 : EA A E B C E F := «lemma:equalanglestransitive» A E B B E A C E F h41 h37
  have h43 : EE B E F E := («lemma:doublereverse» E F E B h19).1
  have h44 : EE E B E F := («lemma:congruenceflip» B E F E h43).1
  have h47 : NC E A B := by
    have hf : (CO E A B) → False := by
      intro h45
      have h46 : CO B E A := («lemma:collinearorder» E A B h45).2.2.1
      exact nc_co_false h34 h46
    exact nc_of_not_co hf
  have h48 : EE E A E C := h11.2
  have h49 : EE E B E F := h44
  have h50 : EA A E B C E F := h42
  have h51 : (EE A B C F) ∧ (EA E A B E C F) ∧ (EA E B A E F C) := «proposition:04» E A E C B F h48 h49 h50
  have h52 : EA E A B E C F := h51.2.1
  have h55 : NC B A E := by
    have hf : (CO B A E) → False := by
      intro h53
      have h54 : CO E A B := («lemma:collinearorder» B A E h53).2.2.2.2
      exact nc_co_false h47 h54
    exact nc_of_not_co hf
  have h56 : RA A C E := «lemma:ray4» A E C (Or.inl h35) h23
  have h57 : B = B := «cn:equalityreflexive» B
  have h58 : NE A B := («lemma:angledistinct» E A B E C F h52).2.1
  have h59 : NE B A := «lemma:inequalitysymmetric» A B h58
  have h60 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h57)) h58
  have h63 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h61
      have h62 : CO A B C := («lemma:collinearorder» B A C h61).1
      exact nc_co_false h3 h62
    exact nc_of_not_co hf
  have h64 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h63
  have h65 : EA B A C B A E := «lemma:equalangleshelper» B A C B A C B E h64 h60 h56
  have h66 : EA B A E E A B := «lemma:ABCequalsCBA» B A E h55
  have h67 : EA B A C E A B := «lemma:equalanglestransitive» B A C B A E E A B h65 h66
  have h68 : EA B A C E C F := «lemma:equalanglestransitive» B A C E A B E C F h67 h52
  have h69 : BE C E A := «axiom:betweennesssymmetry» A E C h35
  have h70 : NE C E := («lemma:betweennotequal» C E A h69).2.1
  have h71 : RA C E A := «lemma:ray4» C A E (Or.inr (Or.inr (h69))) h70
  have h72 : F = F := «cn:equalityreflexive» F
  have h86 : NC E C F := by
    have hf : (CO E C F) → False := by
      intro h73
      have h74 : CO B E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36))))
      have h75 : CO F E B := («lemma:collinearorder» B E F h74).2.2.2.2
      have h76 : CO F E C := («lemma:collinearorder» E C F h73).2.2.1
      have h77 : NE E F := («lemma:betweennotequal» B E F h36).1
      have h78 : NE F E := «lemma:inequalitysymmetric» E F h77
      have h79 : CO E B C := «lemma:collinear4» F E B C h75 h76 h78
      have h80 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
      have h81 : CO E C B := («lemma:collinearorder» E B C h79).2.2.2.1
      have h82 : CO E C A := («lemma:collinearorder» A E C h80).2.1
      have h83 : NE E C := («lemma:betweennotequal» A E C h35).1
      have h84 : CO C B A := «lemma:collinear4» E C B A h81 h82 h83
      have h85 : CO A B C := («lemma:collinearorder» C B A h84).2.2.2.2
      exact nc_co_false h3 h85
    exact nc_of_not_co hf
  have h89 : NE C F := by
    intro h87
    have h88 : CO E C F := Or.inr (Or.inr (Or.inl h87))
    exact nc_co_false h86 h88
  have h90 : RA C F F := «lemma:ray4» C F F (Or.inr (Or.inl h72)) h89
  have h91 : EA E C F E C F := «lemma:equalanglesreflexive» E C F h86
  have h92 : EA E C F A C F := «lemma:equalangleshelper» E C F E C F A F h91 h71 h90
  have h93 : EA B A C A C F := «lemma:equalanglestransitive» B A C E C F A C F h68 h92
  have h94 : BE B C D := h2
  have h95 : BE D C B := «axiom:betweennesssymmetry» B C D h94
  have h96 : BE B E F := h18.1
  have h97 : BE F E B := «axiom:betweennesssymmetry» B E F h96
  have h118 : NC D B F := by
    have hf : (CO D B F) → False := by
      intro h98
      have h99 : CO F B D := («lemma:collinearorder» D B F h98).2.2.2.2
      have h100 : CO B E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h96))))
      have h101 : CO F B E := («lemma:collinearorder» B E F h100).2.2.1
      have h102 : NE B F := («lemma:betweennotequal» B E F h96).2.2
      have h103 : NE F B := «lemma:inequalitysymmetric» B F h102
      have h104 : CO B D E := «lemma:collinear4» F B D E h99 h101 h103
      have h105 : CO D B E := («lemma:collinearorder» B D E h104).1
      have h106 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h94))))
      have h107 : CO D B C := («lemma:collinearorder» B C D h106).2.2.1
      have h108 : NE B D := («lemma:betweennotequal» B C D h94).2.2
      have h109 : NE D B := «lemma:inequalitysymmetric» B D h108
      have h110 : CO B E C := «lemma:collinear4» D B E C h105 h107 h109
      have h111 : CO E C B := («lemma:collinearorder» B E C h110).2.1
      have h112 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
      have h113 : CO E C A := («lemma:collinearorder» A E C h112).2.1
      have h114 : NE E C := («lemma:betweennotequal» A E C h35).1
      have h115 : CO C B A := «lemma:collinear4» E C B A h111 h113 h114
      have h116 : CO A B C := («lemma:collinearorder» C B A h115).2.2.2.2
      have h117 : NC A B C := h3
      exact nc_co_false h117 h116
    exact nc_of_not_co hf
  obtain ⟨H, h119⟩ := «postulate:Pasch-inner» D C B F E h95 h97 h118
  have h120 : BE D H E := h119.1
  have h121 : BE F H C := h119.2
  have h122 : BE C H F := «axiom:betweennesssymmetry» F H C h121
  have h123 : RA C F H := «lemma:ray4» C H F (Or.inl h122) h89
  have h124 : A = A := «cn:equalityreflexive» A
  have h125 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h124)) h24
  have h126 : EA B A C A C H := «lemma:equalangleshelper» B A C A C F A H h93 h125 h123
  have h127 : EA B A C A C F := «lemma:equalangleshelper» B A C A C F A F h93 h125 h90
  have h128 : BE E H D := «axiom:betweennesssymmetry» D H E h120
  have h129 : RA C A E := «lemma:ray5» C E A h71
  have h130 : D = D := «cn:equalityreflexive» D
  have h131 : NE D C := («lemma:betweennotequal» D C B h95).2.1
  have h132 : NE C D := «lemma:inequalitysymmetric» D C h131
  have h133 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h130)) h132
  have h134 : EA B A C A C H := «lemma:equalanglestransitive» B A C B A C A C H h64 h126
  have h135 : AO B A C A C D := ⟨E, H, D, h128, h129, h133, h134⟩
  have h136 : NE B C := («lemma:betweennotequal» B C D h94).2.1
  obtain ⟨e, h137⟩ := «proposition:10» B C h136
  have h138 : BE B e C := h137.1
  have h139 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h138))))
  have h143 : NE A e := by
    intro h140
    have h141 : BE B A C := by subst h140; exact h138
    have h142 : CO B A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h141))))
    exact nc_co_false h63 h142
  have h144 : NE e A := «lemma:inequalitysymmetric» A e h143
  obtain ⟨f, h145⟩ := «lemma:extension» A e e A h143 h144
  have h146 : EE e f e A := h145.2
  have h150 : NE B C := by
    intro h147
    have h148 : CO B A C := Or.inr (Or.inl h147)
    have h149 : NC B A C := h63
    exact nc_co_false h149 h148
  have h158 : NC A e B := by
    have hf : (CO A e B) → False := by
      intro h151
      have h152 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h138))))
      have h153 : CO e B A := («lemma:collinearorder» A e B h151).2.1
      have h154 : CO e B C := («lemma:collinearorder» B e C h152).1
      have h155 : NE B e := («lemma:betweennotequal» B e C h138).2.1
      have h156 : NE e B := «lemma:inequalitysymmetric» B e h155
      have h157 : CO B A C := «lemma:collinear4» e B A C h153 h154 h156
      exact nc_co_false h63 h157
    exact nc_of_not_co hf
  have h159 : BE B e C := h137.1
  have h160 : BE A e f := h145.1
  have h161 : EA A e B C e f := («proposition:15» A e f B C h160 h159 h158).1
  have h164 : NC B e A := by
    have hf : (CO B e A) → False := by
      intro h162
      have h163 : CO A e B := («lemma:collinearorder» B e A h162).2.2.2.2
      exact nc_co_false h158 h163
    exact nc_of_not_co hf
  have h165 : EA B e A A e B := «lemma:ABCequalsCBA» B e A h164
  have h166 : EA B e A C e f := «lemma:equalanglestransitive» B e A A e B C e f h165 h161
  have h167 : EE A e f e := («lemma:doublereverse» e f e A h146).1
  have h168 : EE e A e f := («lemma:congruenceflip» A e f e h167).1
  have h171 : NC e B A := by
    have hf : (CO e B A) → False := by
      intro h169
      have h170 : CO A e B := («lemma:collinearorder» e B A h169).2.2.1
      exact nc_co_false h158 h170
    exact nc_of_not_co hf
  have h172 : EE e B e C := h137.2
  have h173 : EE e A e f := h168
  have h174 : EA B e A C e f := h166
  have h175 : (EE B A C f) ∧ (EA e B A e C f) ∧ (EA e A B e f C) := «proposition:04» e B e C A f h172 h173 h174
  have h176 : EA e B A e C f := h175.2.1
  have h179 : NC A B e := by
    have hf : (CO A B e) → False := by
      intro h177
      have h178 : CO e B A := («lemma:collinearorder» A B e h177).2.2.2.2
      exact nc_co_false h171 h178
    exact nc_of_not_co hf
  have h180 : RA B C e := «lemma:ray4» B e C (Or.inl h159) h150
  have h181 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h124)) h59
  have h184 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h182
      have h183 : CO B A C := («lemma:collinearorder» A B C h182).1
      exact nc_co_false h63 h183
    exact nc_of_not_co hf
  have h185 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h184
  have h186 : EA A B C A B e := «lemma:equalangleshelper» A B C A B C A e h185 h181 h180
  have h187 : EA A B e e B A := «lemma:ABCequalsCBA» A B e h179
  have h188 : EA A B C e B A := «lemma:equalanglestransitive» A B C A B e e B A h186 h187
  have h189 : EA A B C e C f := «lemma:equalanglestransitive» A B C e B A e C f h188 h176
  have h190 : BE C e B := «axiom:betweennesssymmetry» B e C h159
  have h191 : NE C e := («lemma:betweennotequal» C e B h190).2.1
  have h192 : RA C e B := «lemma:ray4» C B e (Or.inr (Or.inr (h190))) h191
  have h193 : f = f := «cn:equalityreflexive» f
  have h194 : NC e C f := «lemma:equalanglesNC» A B C e C f h189
  have h197 : NE C f := by
    intro h195
    have h196 : CO e C f := Or.inr (Or.inr (Or.inl h195))
    exact nc_co_false h194 h196
  have h198 : RA C f f := «lemma:ray4» C f f (Or.inr (Or.inl h193)) h197
  have h211 : NC e C f := by
    have hf : (CO e C f) → False := by
      intro h199
      have h200 : CO A e f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h160))))
      have h201 : CO f e A := («lemma:collinearorder» A e f h200).2.2.2.2
      have h202 : CO f e C := («lemma:collinearorder» e C f h199).2.2.1
      have h203 : NE e f := («lemma:betweennotequal» A e f h160).1
      have h204 : NE f e := «lemma:inequalitysymmetric» e f h203
      have h205 : CO e A C := «lemma:collinear4» f e A C h201 h202 h204
      have h206 : CO e C A := («lemma:collinearorder» e A C h205).2.2.2.1
      have h207 : CO e C B := («lemma:collinearorder» B e C h139).2.1
      have h208 : NE e C := («lemma:betweennotequal» B e C h159).1
      have h209 : CO C A B := «lemma:collinear4» e C A B h206 h207 h208
      have h210 : CO B A C := («lemma:collinearorder» C A B h209).2.2.2.2
      exact nc_co_false h63 h210
    exact nc_of_not_co hf
  have h212 : EA e C f e C f := «lemma:equalanglesreflexive» e C f h211
  have h213 : EA e C f B C f := «lemma:equalangleshelper» e C f e C f B f h212 h192 h198
  have h214 : EA A B C B C f := «lemma:equalanglestransitive» A B C e C f B C f h189 h213
  have h215 : BE A C G := h26.1
  have h216 : BE G C A := «axiom:betweennesssymmetry» A C G h215
  have h217 : NE G C := («lemma:betweennotequal» G C A h216).2.1
  have h218 : NE C G := «lemma:inequalitysymmetric» G C h217
  have h219 : BE A e f := h145.1
  have h220 : BE f e A := «axiom:betweennesssymmetry» A e f h219
  have h241 : NC G A f := by
    have hf : (CO G A f) → False := by
      intro h221
      have h222 : CO f A G := («lemma:collinearorder» G A f h221).2.2.2.2
      have h223 : CO A e f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h219))))
      have h224 : CO f A e := («lemma:collinearorder» A e f h223).2.2.1
      have h225 : NE A f := («lemma:betweennotequal» A e f h219).2.2
      have h226 : NE f A := «lemma:inequalitysymmetric» A f h225
      have h227 : CO A G e := «lemma:collinear4» f A G e h222 h224 h226
      have h228 : CO G A e := («lemma:collinearorder» A G e h227).1
      have h229 : CO A C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h215))))
      have h230 : CO G A C := («lemma:collinearorder» A C G h229).2.2.1
      have h231 : NE A G := («lemma:betweennotequal» A C G h215).2.2
      have h232 : NE G A := «lemma:inequalitysymmetric» A G h231
      have h233 : CO A e C := «lemma:collinear4» G A e C h228 h230 h232
      have h234 : CO e C A := («lemma:collinearorder» A e C h233).2.1
      have h235 : CO B e C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h159))))
      have h236 : CO e C B := («lemma:collinearorder» B e C h235).2.1
      have h237 : NE e C := («lemma:betweennotequal» B e C h159).1
      have h238 : CO C A B := «lemma:collinear4» e C A B h234 h236 h237
      have h239 : CO A B C := («lemma:collinearorder» C A B h238).2.1
      have h240 : NC A B C := h3
      exact nc_co_false h240 h239
    exact nc_of_not_co hf
  obtain ⟨h, h242⟩ := «postulate:Pasch-inner» G C A f e h216 h220 h241
  have h243 : BE G h e := h242.1
  have h244 : BE f h C := h242.2
  have h245 : BE C h f := «axiom:betweennesssymmetry» f h C h244
  have h246 : NE h C := («lemma:betweennotequal» f h C h244).1
  have h247 : NE C h := «lemma:inequalitysymmetric» h C h246
  have h248 : RA C h f := «lemma:ray4» C f h (Or.inr (Or.inr (h245))) h247
  have h249 : RA C f h := «lemma:ray5» C h f h248
  have h250 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h57)) h10
  have h251 : EA A B C B C h := «lemma:equalangleshelper» A B C B C f B h h214 h250 h249
  have h252 : EA A B C B C f := «lemma:equalangleshelper» A B C B C h B f h251 h250 h248
  have h253 : BE e h G := «axiom:betweennesssymmetry» G h e h243
  have h254 : BE C e B := «axiom:betweennesssymmetry» B e C h159
  have h255 : RA C e B := «lemma:ray4» C B e (Or.inr (Or.inr (h254))) h191
  have h256 : RA C B e := «lemma:ray5» C e B h255
  have h257 : G = G := «cn:equalityreflexive» G
  have h258 : RA C G G := «lemma:ray4» C G G (Or.inr (Or.inl h257)) h218
  have h259 : EA A B C B C h := «lemma:equalanglestransitive» A B C A B C B C h h185 h251
  have h260 : AO A B C B C G := ⟨e, h, G, h253, h256, h258, h259⟩
  have h268 : NC G C B := by
    have hf : (CO G C B) → False := by
      intro h261
      have h262 : CO A C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h215))))
      have h263 : CO G C A := («lemma:collinearorder» A C G h262).2.2.2.2
      have h264 : NE C G := («lemma:betweennotequal» A C G h215).1
      have h265 : NE G C := «lemma:inequalitysymmetric» C G h264
      have h266 : CO C B A := «lemma:collinear4» G C B A h261 h263 h265
      have h267 : CO A B C := («lemma:collinearorder» C B A h266).2.2.2.2
      exact nc_co_false h3 h267
    exact nc_of_not_co hf
  have h269 : EA G C B D C A := («proposition:15» G C A B D h216 h94 h268).1
  have h278 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h270
      have h271 : CO D C A := («lemma:collinearorder» A C D h270).2.2.2.2
      have h272 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h94))))
      have h273 : CO D C B := («lemma:collinearorder» B C D h272).2.2.2.2
      have h274 : NE C D := («lemma:betweennotequal» B C D h94).1
      have h275 : NE D C := «lemma:inequalitysymmetric» C D h274
      have h276 : CO C A B := «lemma:collinear4» D C A B h271 h273 h275
      have h277 : CO A B C := («lemma:collinearorder» C A B h276).2.1
      exact nc_co_false h3 h277
    exact nc_of_not_co hf
  have h279 : EA G C B B C G := «lemma:ABCequalsCBA» G C B h268
  have h280 : AO A B C G C B := «lemma:angleorderrespectscongruence» A B C B C G G C B h260 h279
  have h283 : NC D C A := by
    have hf : (CO D C A) → False := by
      intro h281
      have h282 : CO A C D := («lemma:collinearorder» D C A h281).2.2.2.2
      exact nc_co_false h278 h282
    exact nc_of_not_co hf
  have h284 : EA D C A A C D := «lemma:ABCequalsCBA» D C A h283
  have h285 : EA G C B A C D := «lemma:equalanglestransitive» G C B D C A A C D h269 h284
  have h286 : EA A C D G C B := «lemma:equalanglessymmetric» G C B A C D h285
  have h287 : AO A B C G C B := h280
  have h288 : AO A B C A C D := «lemma:angleorderrespectscongruence» A B C G C B A C D h287 h286
  have h291 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h289
      have h290 : CO A B C := («lemma:collinearorder» C B A h289).2.2.2.2
      exact nc_co_false h3 h290
    exact nc_of_not_co hf
  have h292 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h291
  have h293 : AO C B A A C D := «lemma:angleorderrespectscongruence2» A B C A C D C B A h288 h292
  have h294 : (AO B A C A C D) ∧ (AO C B A A C D) := ⟨h135, h293⟩
  exact h294

end Euclid
