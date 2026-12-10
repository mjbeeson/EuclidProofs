import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_9_5a
import EuclidLean.L_9_5b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_outerconnectivity
import EuclidLean.L_twolines2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:planeseparation» (C D A B E : 𝕄) (h1 : SS C D A B) (h2 : OS D A B E) :
    OS C A B E := by
  obtain ⟨Q, G, H, h3⟩ := id h1
  have h4 : CO A B G := h3.1
  have h5 : CO A B H := h3.2.1
  have h6 : BE C G Q := h3.2.2.1
  have h7 : BE D H Q := h3.2.2.2.1
  have h8 : NC A B C := h3.2.2.2.2.1
  have h11 : NE A B := by
    intro h9
    have h10 : CO A B C := Or.inl h9
    exact nc_co_false h8 h10
  have h12 : NE B A := «lemma:inequalitysymmetric» A B h11
  obtain ⟨W, h13⟩ := id h2
  have h14 : BE D W E := h13.1
  have h15 : NE C G := («lemma:betweennotequal» C G Q h6).2.1
  have h16 : NE G C := «lemma:inequalitysymmetric» C G h15
  have h17 : NE G Q := («lemma:betweennotequal» C G Q h6).1
  have h429 : OS C A B E := by
    have hor : (CO C Q D) ∨ (NC C Q D) := Classical.byCases (fun h : CO C Q D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
    rcases hor with h19 | h204
    · have h202 : OS C A B E := by
        have hf : (¬(OS C A B E)) → False := by
          intro h20
          have h21 : CO Q C D := («lemma:collinearorder» C Q D h19).1
          have h55 : G = H := by
            have hf : (NE G H) → False := by
              intro h22
              have h23 : CO A B G := h3.1
              have h24 : CO A B H := h3.2.1
              have h25 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
              have h26 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
              have h27 : CO Q C G := («lemma:collinearorder» C G Q h25).2.2.1
              have h28 : NE C Q := («lemma:betweennotequal» C G Q h6).2.2
              have h29 : NE Q C := «lemma:inequalitysymmetric» C Q h28
              have h30 : CO C G D := «lemma:collinear4» Q C G D h27 h21 h29
              have h31 : CO D Q H := («lemma:collinearorder» D H Q h26).2.2.2.1
              have h32 : CO D Q C := («lemma:collinearorder» Q C D h21).2.2.1
              have h35 : NC C A B := by
                have hf : (CO C A B) → False := by
                  intro h33
                  have h34 : CO A B C := («lemma:collinearorder» C A B h33).2.1
                  exact nc_co_false h8 h34
                exact nc_of_not_co hf
              have h36 : (NC C A B) ∨ (NC D A B) := Or.inl h35
              have h39 : ¬((CO C A B) ∧ (CO D A B)) := by
                intro h37
                have h38 : (NC C A B) ∨ (NC D A B) := h36
                exact Or.elim h38 (fun h => nc_co_false h h37.1) (fun h => (fun h => nc_co_false h h37.2) h)
              have h40 : CO G A B := («lemma:collinearorder» A B G h23).2.2.1
              have h41 : CO H A B := («lemma:collinearorder» A B H h24).2.2.1
              have h42 : CO G C D := («lemma:collinearorder» C G D h30).1
              have h43 : CO Q D H := («lemma:collinearorder» D Q H h31).1
              have h44 : CO Q D C := («lemma:collinearorder» D Q C h32).1
              have h45 : NE D Q := («lemma:betweennotequal» D H Q h7).2.2
              have h46 : NE Q D := «lemma:inequalitysymmetric» D Q h45
              have h47 : CO D C H := «lemma:collinear4» Q D C H h44 h43 h46
              have h48 : CO H C D := («lemma:collinearorder» D C H h47).2.2.2.2
              have h52 : NE C D := by
                intro h49
                have h50 : OS D A B E := h2
                have h51 : OS C A B E := by subst h49; exact h2
                exact h20 h51
              have h53 : NE A B := h11
              have h54 : G = H := «lemma:twolines2» C D A B G H h52 h53 h42 h40 h48 h41 h39
              exact h22 h54
            exact Classical.byContradiction hf
          have h56 : BE Q G C := «axiom:betweennesssymmetry» C G Q h6
          have h57 : BE Q H D := «axiom:betweennesssymmetry» D H Q h7
          have h58 : BE Q G D := by subst h55; exact h57
          have h84 : CO E D G := by
            have hf : (NC E D G) → False := by
              intro h59
              have h73 : CO E C G := by
                have hf : (NC E C G) → False := by
                  intro h60
                  have h64 : ¬(BE G C D) := by
                    intro h61
                    have h62 : OS D A B E := h2
                    have h63 : OS C A B E := «lemma:9.5b» D A B E G C h62 h61 h59 h4
                    exact h20 h63
                  have h70 : ¬(BE G D C) := by
                    intro h65
                    have h68 : NC G C E := by
                      have hf : (CO G C E) → False := by
                        intro h66
                        have h67 : CO E C G := («lemma:collinearorder» G C E h66).2.2.2.2
                        exact nc_co_false h60 h67
                      exact nc_of_not_co hf
                    have h69 : OS C A B E := «lemma:9.5a» D A B E G C h2 h65 h68 h4
                    exact h20 h69
                  have h71 : C = D := «lemma:outerconnectivity» Q G C D h56 h58 h64 h70
                  have h72 : OS C A B E := by subst h71; exact h2
                  exact h20 h72
                exact co_of_not_nc hf
              have h74 : CO Q G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h58))))
              have h75 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
              have h76 : NE Q G := («lemma:betweennotequal» Q G D h58).2.1
              have h77 : CO G D C := «lemma:collinear4» Q G D C h74 h75 h76
              have h78 : CO C G D := («lemma:collinearorder» G D C h77).2.2.1
              have h79 : CO C G E := («lemma:collinearorder» E C G h73).2.1
              have h80 : NE G C := («lemma:betweennotequal» Q G C h56).1
              have h81 : NE C G := «lemma:inequalitysymmetric» G C h80
              have h82 : CO G D E := «lemma:collinear4» C G D E h78 h79 h81
              have h83 : CO E D G := («lemma:collinearorder» G D E h82).2.2.2.2
              exact nc_co_false h59 h83
            exact co_of_not_nc hf
          have h85 : CO A B W := h13.2.1
          have h86 : CO A B G := h3.1
          have h87 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
          have h88 : CO D E W := («lemma:collinearorder» D W E h87).2.2.2.1
          have h89 : CO D E G := («lemma:collinearorder» E D G h84).1
          have h90 : NE D E := («lemma:betweennotequal» D W E h14).2.2
          have h91 : CO E W G := «lemma:collinear4» D E W G h88 h89 h90
          have h92 : CO E W D := («lemma:collinearorder» D E W h88).2.1
          have h93 : NE W E := («lemma:betweennotequal» D W E h14).1
          have h94 : NE E W := «lemma:inequalitysymmetric» W E h93
          have h95 : CO W G D := «lemma:collinear4» E W G D h91 h92 h94
          have h96 : CO B W G := «lemma:collinear4» A B W G h85 h86 h11
          have h97 : CO W G B := («lemma:collinearorder» B W G h96).2.1
          have h98 : CO B A W := («lemma:collinearorder» A B W h85).1
          have h99 : CO B A G := («lemma:collinearorder» A B G h86).1
          have h100 : CO A W G := «lemma:collinear4» B A W G h98 h99 h12
          have h101 : CO W G A := («lemma:collinearorder» A W G h100).2.1
          have h123 : W = G := by
            have hf : (NE W G) → False := by
              intro h102
              have h103 : CO G D B := «lemma:collinear4» W G D B h95 h97 h102
              have h104 : CO G B D := («lemma:collinearorder» G D B h103).2.2.2.1
              have h105 : CO G B A := («lemma:collinearorder» B A G h99).2.2.1
              have h110 : G = B := by
                have hf : (NE G B) → False := by
                  intro h106
                  have h107 : CO B D A := «lemma:collinear4» G B D A h104 h105 h106
                  have h108 : CO A B D := («lemma:collinearorder» B D A h107).2.2.1
                  have h109 : NC A B D := h3.2.2.2.2.2
                  exact nc_co_false h109 h108
                exact Classical.byContradiction hf
              have h111 : CO G D A := «lemma:collinear4» W G D A h95 h101 h102
              have h112 : CO G A D := («lemma:collinearorder» G D A h111).2.2.2.1
              have h113 : CO G A B := («lemma:collinearorder» A B G h86).2.2.1
              have h118 : G = A := by
                have hf : (NE G A) → False := by
                  intro h114
                  have h115 : CO A D B := «lemma:collinear4» G A D B h112 h113 h114
                  have h116 : CO A B D := («lemma:collinearorder» A D B h115).2.2.2.1
                  have h117 : NC A B D := h3.2.2.2.2.2
                  exact nc_co_false h117 h116
                exact Classical.byContradiction hf
              have h119 : A = G := «lemma:equalitysymmetric» G A h118
              have h120 : B = G := «lemma:equalitysymmetric» G B h110
              have h121 : A = B := «cn:equalitytransitive» A G B h119 h120
              have h122 : NE A B := h11
              exact h122 h121
            exact Classical.byContradiction hf
          have h124 : BE D W E := h13.1
          have h125 : BE D G E := by subst h123; exact h14
          have h126 : BE E G D := «axiom:betweennesssymmetry» D G E h125
          have h131 : ¬(BE G D C) := by
            intro h127
            have h128 : BE E G C := «lemma:3.7b» E G D C h126 h127
            have h129 : BE C G E := «axiom:betweennesssymmetry» E G C h128
            have h130 : OS C A B E := ⟨G, h129, h86, h8⟩
            exact h20 h130
          have h136 : ¬(BE G C D) := by
            intro h132
            have h133 : BE E G C := «axiom:innertransitivity» E G D C h126 h132
            have h134 : BE C G E := «axiom:betweennesssymmetry» E G C h133
            have h135 : OS C A B E := ⟨G, h134, h86, h8⟩
            exact h20 h135
          have h157 : ¬(BE C G D) := by
            intro h137
            have h138 : BE D G Q := by subst h55; exact h7
            have h139 : BE C G Q := h3.2.2.1
            have h140 : BE D G C := «axiom:betweennesssymmetry» C G D h137
            have h147 : ¬(BE G D C) := by
              intro h141
              have h142 : BE C D G := «axiom:betweennesssymmetry» G D C h141
              have h143 : BE D G C := h140
              have h144 : BE C G C := «lemma:3.7a» C D G C h142 h143
              have h145 : NE C C := («lemma:betweennotequal» C G C h144).2.2
              have h146 : C = C := «cn:equalityreflexive» C
              exact h145 h146
            have h152 : ¬(BE G C D) := by
              intro h148
              have h149 : BE C G C := «axiom:innertransitivity» C G D C h137 h148
              have h150 : NE C C := («lemma:betweennotequal» C G C h149).2.2
              have h151 : C = C := «cn:equalityreflexive» C
              exact h150 h151
            have h153 : BE Q G D := «axiom:betweennesssymmetry» D G Q h138
            have h154 : BE Q G C := «axiom:betweennesssymmetry» C G Q h139
            have h155 : C = D := «lemma:outerconnectivity» Q G C D h154 h153 h152 h147
            have h156 : OS C A B E := by subst h155; exact h2
            exact h20 h156
          have h158 : CO Q C D := («lemma:collinearorder» C Q D h19).1
          have h159 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
          have h160 : CO Q C G := («lemma:collinearorder» Q G C h159).2.2.2.1
          have h161 : NE Q C := («lemma:betweennotequal» Q G C h56).2.2
          have h162 : CO C D G := «lemma:collinear4» Q C D G h158 h160 h161
          have h163 : CO G C D := («lemma:collinearorder» C D G h162).2.2.1
          have h164 : (G = C) ∨ (G = D) ∨ (C = D) ∨ (BE C G D) ∨ (BE G C D) ∨ (BE G D C) := h163
          have h201 : OS C A B E := by
            rcases h164 with h166 | h173 | h180 | h186 | h191 | h196
            · have h171 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h167
                  have h168 : CO A B G := h3.1
                  have h169 : CO A B C := by subst h166; exact h4
                  have h170 : NC A B C := h3.2.2.2.2.1
                  exact nc_co_false h170 h169
                exact Classical.byContradiction hf
              exact h171
            · have h178 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h174
                  have h175 : CO A B G := h3.1
                  have h176 : CO A B D := by subst h173; exact h4
                  have h177 : NC A B D := h3.2.2.2.2.2
                  exact nc_co_false h177 h176
                exact Classical.byContradiction hf
              exact h178
            · have h184 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h181
                  have h182 : OS D A B E := h2
                  have h183 : OS C A B E := by subst h180; exact h2
                  exact h20 h183
                exact Classical.byContradiction hf
              exact h184
            · have h189 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h187
                  have h188 : ¬(BE C G D) := h157
                  exact h188 h186
                exact Classical.byContradiction hf
              exact h189
            · have h194 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h192
                  have h193 : ¬(BE G C D) := h136
                  exact h193 h191
                exact Classical.byContradiction hf
              exact h194
            · have h199 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h197
                  have h198 : ¬(BE G D C) := h131
                  exact h198 h196
                exact Classical.byContradiction hf
              exact h199
          exact h20 h201
        exact Classical.byContradiction hf
      exact h202
    · have h427 : OS C A B E := by
        have hf : (¬(OS C A B E)) → False := by
          intro h205
          have h208 : NC Q C D := by
            have hf : (CO Q C D) → False := by
              intro h206
              have h207 : CO C Q D := («lemma:collinearorder» Q C D h206).1
              exact nc_co_false h204 h207
            exact nc_of_not_co hf
          obtain ⟨F, h209⟩ := «postulate:Pasch-inner» C G Q D H h6 h7 h204
          have h210 : BE C F H := h209.1
          have h211 : BE D F G := h209.2
          have h212 : BE H F C := «axiom:betweennesssymmetry» C F H h210
          have h213 : BE G F D := «axiom:betweennesssymmetry» D F G h211
          have h316 : NC E D G := by
            have hf : (CO E D G) → False := by
              intro h214
              have h243 : W = G := by
                have hf : (NE W G) → False := by
                  intro h215
                  have h216 : CO D E G := («lemma:collinearorder» E D G h214).1
                  have h217 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
                  have h218 : CO E D G := («lemma:collinearorder» D E G h216).1
                  have h219 : CO E D W := («lemma:collinearorder» D W E h217).2.2.1
                  have h220 : NE D E := («lemma:betweennotequal» D W E h14).2.2
                  have h221 : NE E D := «lemma:inequalitysymmetric» D E h220
                  have h222 : CO D G W := «lemma:collinear4» E D G W h218 h219 h221
                  have h223 : CO G W D := («lemma:collinearorder» D G W h222).2.1
                  have h224 : CO A B W := h13.2.1
                  have h225 : CO A B G := h3.1
                  have h226 : B = B := «cn:equalityreflexive» B
                  have h227 : CO A B B := Or.inr (Or.inr (Or.inl h226))
                  have h228 : NE G W := «lemma:inequalitysymmetric» W G h215
                  have h229 : CO G W B := «lemma:collinear5» A B G W B h11 h225 h224 h227
                  have h230 : CO W D B := «lemma:collinear4» G W D B h223 h229 h228
                  have h231 : CO B A W := («lemma:collinearorder» A B W h224).1
                  have h232 : CO B A G := («lemma:collinearorder» A B G h225).1
                  have h233 : A = A := «cn:equalityreflexive» A
                  have h234 : CO B A A := Or.inr (Or.inr (Or.inl h233))
                  have h235 : NE G W := h228
                  have h236 : CO G W A := «lemma:collinear5» B A G W A h12 h232 h231 h234
                  have h237 : CO W D A := «lemma:collinear4» G W D A h223 h236 h235
                  have h238 : NE D W := («lemma:betweennotequal» D W E h14).2.1
                  have h239 : NE W D := «lemma:inequalitysymmetric» D W h238
                  have h240 : CO D B A := «lemma:collinear4» W D B A h230 h237 h239
                  have h241 : CO A B D := («lemma:collinearorder» D B A h240).2.2.2.2
                  have h242 : NC A B D := h3.2.2.2.2.2
                  exact nc_co_false h242 h241
                exact Classical.byContradiction hf
              have h244 : BE D W E := h13.1
              have h245 : BE D G E := by subst h243; exact h14
              have h246 : BE E G D := «axiom:betweennesssymmetry» D G E h245
              have h247 : BE G F D := «axiom:betweennesssymmetry» D F G h211
              have h248 : BE E G F := «axiom:innertransitivity» E G D F h246 h247
              have h249 : BE H F C := h212
              have h282 : NC H C E := by
                have hf : (CO H C E) → False := by
                  intro h250
                  have h251 : CO H E C := («lemma:collinearorder» H C E h250).2.2.2.1
                  have h252 : CO E H C := («lemma:collinearorder» H E C h251).1
                  have h253 : CO C F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h210))))
                  have h254 : CO H C F := («lemma:collinearorder» C F H h253).2.2.1
                  have h255 : CO H C E := («lemma:collinearorder» E H C h252).2.1
                  have h256 : NE C H := («lemma:betweennotequal» C F H h210).2.2
                  have h257 : NE H C := «lemma:inequalitysymmetric» C H h256
                  have h258 : CO C F E := «lemma:collinear4» H C F E h254 h255 h257
                  have h259 : CO E F C := («lemma:collinearorder» C F E h258).2.2.2.2
                  have h260 : BE D F G := h209.2
                  have h261 : BE D G E := h245
                  have h262 : BE D F E := «lemma:3.6b» D F G E h260 h261
                  have h263 : CO D F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h262))))
                  have h264 : CO E F D := («lemma:collinearorder» D F E h263).2.2.2.2
                  have h265 : NE F E := («lemma:betweennotequal» D F E h262).1
                  have h266 : NE E F := «lemma:inequalitysymmetric» F E h265
                  have h267 : CO F C D := «lemma:collinear4» E F C D h259 h264 h266
                  have h268 : CO F D C := («lemma:collinearorder» F C D h267).2.2.2.1
                  have h269 : CO D F G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h260))))
                  have h270 : CO F D G := («lemma:collinearorder» D F G h269).1
                  have h271 : NE D F := («lemma:betweennotequal» D F E h262).2.1
                  have h272 : NE F D := «lemma:inequalitysymmetric» D F h271
                  have h273 : CO D C G := «lemma:collinear4» F D C G h268 h270 h272
                  have h274 : CO G C D := («lemma:collinearorder» D C G h273).2.2.2.2
                  have h275 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
                  have h276 : CO G C Q := («lemma:collinearorder» C G Q h275).1
                  have h277 : NE C G := («lemma:betweennotequal» C G Q h6).2.1
                  have h278 : NE G C := «lemma:inequalitysymmetric» C G h277
                  have h279 : CO C D Q := «lemma:collinear4» G C D Q h274 h276 h278
                  have h280 : CO Q C D := («lemma:collinearorder» C D Q h279).2.2.1
                  have h281 : NC Q C D := h208
                  exact nc_co_false h281 h280
                exact nc_of_not_co hf
              obtain ⟨M, h283⟩ := «postulate:Pasch-outer» E G F H C h248 h249 h282
              have h284 : BE E M C := h283.1
              have h285 : BE H G M := h283.2
              have h286 : CO H G M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h285))))
              have h287 : CO A B H := h3.2.1
              have h288 : CO A B G := h3.1
              have h289 : CO B H G := «lemma:collinear4» A B H G h287 h288 h11
              have h290 : CO H G B := («lemma:collinearorder» B H G h289).2.1
              have h291 : NE H G := («lemma:betweennotequal» H G M h285).2.1
              have h292 : CO G M B := «lemma:collinear4» H G M B h286 h290 h291
              have h293 : CO G B M := («lemma:collinearorder» G M B h292).2.2.2.1
              have h294 : CO G B A := («lemma:collinearorder» A B G h288).2.2.2.2
              have h311 : CO A B M := by
                have hor : (B = G) ∨ (NE B G) := Classical.byCases (fun h : B = G => Or.inl h) (fun h => Or.inr h)
                rcases hor with h296 | h306
                · have h297 : CO B A H := («lemma:collinearorder» A B H h287).1
                  have h298 : CO B A G := («lemma:collinearorder» A B G h288).1
                  have h299 : CO A H G := «lemma:collinear4» B A H G h297 h298 h12
                  have h300 : CO H G A := («lemma:collinearorder» A H G h299).2.1
                  have h301 : CO H G M := h286
                  have h302 : CO G A M := «lemma:collinear4» H G A M h300 h301 h291
                  have h303 : CO B A M := by subst h296; exact h302
                  have h304 : CO A B M := («lemma:collinearorder» B A M h303).1
                  exact h304
                · have h307 : NE G B := «lemma:inequalitysymmetric» B G h306
                  have h308 : CO B M A := «lemma:collinear4» G B M A h293 h294 h307
                  have h309 : CO A B M := («lemma:collinearorder» B M A h308).2.2.1
                  exact h309
              have h312 : BE C M E := «axiom:betweennesssymmetry» E M C h284
              have h313 : (BE C M E) ∧ (CO A B M) ∧ (NC A B C) := ⟨h312, h311, h8⟩
              have h314 : OS C A B E := ⟨M, h312, h311, h8⟩
              have h315 : ¬(OS C A B E) := h205
              exact h315 h314
            exact nc_of_not_co hf
          have h317 : OS F A B E := «lemma:9.5b» D A B E G F h2 h213 h316 h4
          have h333 : NE G H := by
            intro h318
            have h319 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
            have h320 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
            have h321 : CO Q H D := («lemma:collinearorder» D H Q h319).2.2.2.2
            have h322 : CO Q G C := («lemma:collinearorder» C G Q h320).2.2.2.2
            have h323 : CO Q H C := by subst h318; exact h322
            have h324 : NE H Q := («lemma:betweennotequal» D H Q h7).1
            have h325 : NE Q H := «lemma:inequalitysymmetric» H Q h324
            have h326 : CO H D C := «lemma:collinear4» Q H D C h321 h323 h325
            have h327 : CO H D Q := («lemma:collinearorder» D H Q h319).1
            have h328 : NE D H := («lemma:betweennotequal» D H Q h7).2.1
            have h329 : NE H D := «lemma:inequalitysymmetric» D H h328
            have h330 : CO D C Q := «lemma:collinear4» H D C Q h326 h327 h329
            have h331 : CO C Q D := («lemma:collinearorder» D C Q h330).2.1
            have h332 : NC C Q D := h204
            exact nc_co_false h332 h331
          have h424 : NC H C E := by
            have hf : (CO H C E) → False := by
              intro h334
              have h335 : BE E W D := «axiom:betweennesssymmetry» D W E h14
              have h336 : BE G F D := «axiom:betweennesssymmetry» D F G h211
              obtain ⟨J, h337⟩ := «postulate:Pasch-inner» E W D G F h335 h336 h316
              have h338 : BE E J F := h337.1
              have h339 : BE G J W := h337.2
              have h340 : CO G J W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h339))))
              have h341 : CO E F J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h338)))))
              have h342 : CO F E J := («lemma:collinearorder» E F J h341).1
              have h343 : CO C F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h210))))
              have h344 : CO C H F := («lemma:collinearorder» C F H h343).2.2.2.1
              have h345 : CO C H E := («lemma:collinearorder» H C E h334).1
              have h346 : NE C H := («lemma:betweennotequal» C F H h210).2.2
              have h347 : CO H F E := «lemma:collinear4» C H F E h344 h345 h346
              have h348 : CO F E H := («lemma:collinearorder» H F E h347).2.1
              have h349 : BE E J F := h337.1
              have h350 : NE E F := («lemma:betweennotequal» E J F h349).2.2
              have h351 : NE F E := «lemma:inequalitysymmetric» E F h350
              have h352 : CO F E J := h342
              have h353 : CO F E H := h348
              have h354 : CO G W J := («lemma:collinearorder» G J W h340).2.2.2.1
              have h355 : CO A B G := h3.1
              have h356 : CO A B H := h3.2.1
              have h357 : CO A B W := h13.2.1
              have h358 : CO G H W := «lemma:collinear5» A B G H W h11 h355 h356 h357
              have h359 : CO G W H := («lemma:collinearorder» G H W h358).2.2.2.1
              have h365 : NE G W := by
                intro h360
                have h361 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
                have h362 : CO D G E := by subst h360; exact h361
                have h363 : CO E D G := («lemma:collinearorder» D G E h362).2.2.1
                have h364 : NC E D G := h316
                exact nc_co_false h364 h363
              have h366 : CO E J H := «lemma:collinear4» F E J H h352 h353 h351
              have h367 : CO W J H := «lemma:collinear4» G W J H h354 h359 h365
              have h368 : CO J H E := («lemma:collinearorder» E J H h366).2.1
              have h369 : CO J H W := («lemma:collinearorder» W J H h367).2.1
              have h403 : NE H W := by
                intro h370
                have h371 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
                have h372 : CO D H E := by subst h370; exact h371
                have h373 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
                have h374 : NE D H := («lemma:betweennotequal» D H Q h7).2.1
                have h375 : CO H E Q := «lemma:collinear4» D H E Q h372 h373 h374
                have h376 : CO H E C := («lemma:collinearorder» C H E h345).2.1
                have h377 : NE W E := («lemma:betweennotequal» D W E h14).1
                have h378 : NE H E := by subst h370; exact h377
                have h379 : CO E Q C := «lemma:collinear4» H E Q C h375 h376 h378
                have h380 : CO E C Q := («lemma:collinearorder» E Q C h379).2.2.2.1
                have h381 : CO E C H := («lemma:collinearorder» H E C h376).2.1
                have h389 : E = C := by
                  have hf : (NE E C) → False := by
                    intro h382
                    have h383 : CO C Q H := «lemma:collinear4» E C Q H h380 h381 h382
                    have h384 : CO H Q C := («lemma:collinearorder» C Q H h383).2.2.2.2
                    have h385 : CO H Q D := («lemma:collinearorder» D H Q h373).2.1
                    have h386 : NE H Q := («lemma:betweennotequal» D H Q h7).1
                    have h387 : CO Q C D := «lemma:collinear4» H Q C D h384 h385 h386
                    have h388 : NC Q C D := h208
                    exact nc_co_false h388 h387
                  exact Classical.byContradiction hf
                have h390 : CO E W D := («lemma:collinearorder» D W E h371).2.2.2.2
                have h391 : CO C W D := by subst h389; exact h390
                have h392 : CO C H D := by subst h370; exact h391
                have h393 : CO D H C := («lemma:collinearorder» C H D h392).2.2.2.2
                have h394 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
                have h395 : NE D H := («lemma:betweennotequal» D H Q h7).2.1
                have h396 : CO H C Q := «lemma:collinear4» D H C Q h393 h394 h395
                have h397 : CO H Q C := («lemma:collinearorder» H C Q h396).2.2.2.1
                have h398 : CO H Q D := («lemma:collinearorder» D H Q h394).2.1
                have h399 : NE H Q := («lemma:betweennotequal» D H Q h7).1
                have h400 : CO Q C D := «lemma:collinear4» H Q C D h397 h398 h399
                have h401 : CO C Q D := («lemma:collinearorder» Q C D h400).1
                have h402 : NC C Q D := h204
                exact nc_co_false h402 h401
              have h415 : J = H := by
                have hf : (NE J H) → False := by
                  intro h404
                  have h405 : CO H E W := «lemma:collinear4» J H E W h368 h369 h404
                  have h406 : CO H W E := («lemma:collinearorder» H E W h405).2.2.2.1
                  have h407 : CO H W G := («lemma:collinearorder» G H W h358).2.1
                  have h408 : CO W E G := «lemma:collinear4» H W E G h406 h407 h403
                  have h409 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
                  have h410 : CO W E D := («lemma:collinearorder» D W E h409).2.1
                  have h411 : NE W E := («lemma:betweennotequal» D W E h14).1
                  have h412 : CO E G D := «lemma:collinear4» W E G D h408 h410 h411
                  have h413 : CO E D G := («lemma:collinearorder» E G D h412).2.2.2.1
                  have h414 : NC E D G := h316
                  exact nc_co_false h414 h413
                exact Classical.byContradiction hf
              have h416 : BE E J F := h337.1
              have h417 : BE E H F := by subst h415; exact h338
              have h418 : BE F H E := «axiom:betweennesssymmetry» E H F h417
              have h419 : BE C F H := h209.1
              have h420 : BE C H E := «lemma:3.7a» C F H E h419 h418
              have h421 : CO A B H := h3.2.1
              have h422 : OS C A B E := ⟨H, h420, h421, h8⟩
              have h423 : ¬(OS C A B E) := h205
              exact h423 h422
            exact nc_of_not_co hf
          have h425 : OS C A B E := «lemma:9.5a» F A B E H C h317 h212 h424 h5
          have h426 : ¬(OS C A B E) := h205
          exact h426 h425
        exact Classical.byContradiction hf
      exact h427
  exact h429

end Euclid
