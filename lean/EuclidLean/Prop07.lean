import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_droppedperpendicularunique
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_fiveline
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_interior5
import EuclidLean.L_layoffunique
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:07» (A B C D : 𝕄) (h1 : NE A B) (h2 : EE C A D A) (h3 : EE C B D B) (h4 : SS C D A B) :
    C = D := by
  obtain ⟨v1_X, v2_U, v3_V, h5'⟩ := id h4
  have h5 : NC A B C := h5'.2.2.2.2.1
  obtain ⟨F, h6⟩ := «proposition:12» A B C h1 h5
  obtain ⟨H, h7⟩ := id h6
  have h8 : CO A B F := h7.2.1
  have h9 : CO A B H := h7.2.2.1
  have h12 : NE C F := by
    intro h10
    have h11 : CO A B C := by subst h10; exact h8
    exact nc_co_false h5 h11
  have h13 : NE C F := h12
  have h14 : NE F C := «lemma:inequalitysymmetric» C F h13
  obtain ⟨E, h15⟩ := «lemma:extension» C F F C h13 h14
  have h16 : BE C F E := h15.1
  have h17 : EE F E F C := h15.2
  have h48 : EE A C A E := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h19 | h24
    · have h20 : EE F E F C := h15.2
      have h21 : EE A E A C := by subst h19; exact h17
      have h22 : EE A C A E := «lemma:congruencesymmetric» A E A C h21
      exact h22
    · have h25 : CO A B F := h7.2.1
      have h26 : CO A B H := h7.2.2.1
      have h27 : NE B A := «lemma:inequalitysymmetric» A B h1
      have h28 : CO B A F := («lemma:collinearorder» A B F h25).1
      have h29 : CO B A H := («lemma:collinearorder» A B H h26).1
      have h30 : CO A F H := «lemma:collinear4» B A F H h28 h29 h27
      have h31 : CO H F A := («lemma:collinearorder» A F H h30).2.2.2.2
      have h32 : RR H F C := h7.2.2.2
      have h33 : RR A F C := «lemma:collinearright» H F C A h32 h31 h24
      have h34 : RR C F A := «lemma:8.2» A F C h33
      obtain ⟨P, h35⟩ := id h34
      have h36 : EE C A P A := h35.2.2.1
      have h37 : BE C F E := h15.1
      have h38 : BE C F P := h35.1
      have h39 : EE C F P F := h35.2.1
      have h40 : EE F E F C := h15.2
      have h41 : EE F E C F := («lemma:congruenceflip» F E F C h40).2.2
      have h42 : EE F E P F := «lemma:congruencetransitive» F E C F P F h41 h39
      have h43 : EE F E F P := («lemma:congruenceflip» F E P F h42).2.2
      have h44 : E = P := «lemma:extensionunique» C F E P h37 h38 h43
      have h45 : EE C A E A := by subst h44; exact h36
      have h46 : EE A C A E := («lemma:congruenceflip» C A E A h45).1
      exact h46
  have h80 : EE B C B E := by
    have hor : (B = F) ∨ (NE B F) := Classical.byCases (fun h : B = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h50 | h55
    · have h51 : EE F E F C := h15.2
      have h52 : EE B E B C := by subst h50; exact h17
      have h53 : EE B C B E := «lemma:congruencesymmetric» B E B C h52
      exact h53
    · have h56 : CO A B F := h7.2.1
      have h57 : CO B A F := («lemma:collinearorder» A B F h56).1
      have h58 : CO B A H := («lemma:collinearorder» A B H h9).1
      have h59 : NE A B := h1
      have h60 : CO A B F := («lemma:collinearorder» B A F h57).1
      have h61 : CO A B H := («lemma:collinearorder» B A H h58).1
      have h62 : CO B F H := «lemma:collinear4» A B F H h60 h61 h59
      have h63 : CO H F B := («lemma:collinearorder» B F H h62).2.2.2.2
      have h64 : RR H F C := h7.2.2.2
      have h65 : RR B F C := «lemma:collinearright» H F C B h64 h63 h55
      have h66 : RR C F B := «lemma:8.2» B F C h65
      obtain ⟨P, h67⟩ := id h66
      have h68 : EE C B P B := h67.2.2.1
      have h69 : BE C F E := h15.1
      have h70 : BE C F P := h67.1
      have h71 : EE C F P F := h67.2.1
      have h72 : EE F E F C := h15.2
      have h73 : EE F E C F := («lemma:congruenceflip» F E F C h72).2.2
      have h74 : EE F E P F := «lemma:congruencetransitive» F E C F P F h73 h71
      have h75 : EE F E F P := («lemma:congruenceflip» F E P F h74).2.2
      have h76 : E = P := «lemma:extensionunique» C F E P h69 h70 h75
      have h77 : EE C B E B := by subst h76; exact h68
      have h78 : EE B C B E := («lemma:congruenceflip» C B E B h77).1
      exact h78
  have h81 : OS C A B E := ⟨F, h16, h8, h5⟩
  have h82 : SS D C A B := («lemma:samesidesymmetric» C D A B h4).1
  have h83 : OS D A B E := «lemma:planeseparation» D C A B E h82 h81
  obtain ⟨G, h84⟩ := id h83
  have h85 : BE D G E := h84.1
  have h86 : CO A B G := h84.2.1
  have h87 : EE A C A E := h48
  have h88 : EE C A D A := h2
  have h89 : EE E A C A := («lemma:doublereverse» A C A E h87).1
  have h90 : EE A E C A := («lemma:congruenceflip» E A C A h89).2.1
  have h91 : EE A E D A := «lemma:congruencetransitive» A E C A D A h90 h88
  have h92 : EE A E A D := («lemma:congruenceflip» A E D A h91).2.2
  have h93 : EE A D A E := «lemma:congruencesymmetric» A E A D h92
  have h94 : EE B D B C := («lemma:doublereverse» C B D B h3).1
  have h95 : EE B D B E := «lemma:congruencetransitive» B D B C B E h94 h80
  have h96 : EE A G A G := «cn:congruencereflexive» A G
  have h97 : EE G B G B := «cn:congruencereflexive» G B
  have h98 : CO A B G := h84.2.1
  have h99 : (A = B) ∨ (A = G) ∨ (B = G) ∨ (BE B A G) ∨ (BE A B G) ∨ (BE A G B) := h98
  have h137 : EE G D G E := by
    rcases h99 with h101 | h106 | h110 | h114 | h122 | h130
    · have h104 : EE G D G E := by
        have hf : (¬(EE G D G E)) → False := by
          intro h102
          have h103 : NE A B := h1
          exact h103 h101
        exact Classical.byContradiction hf
      exact h104
    · have h107 : EE A D A E := «lemma:congruencesymmetric» A E A D h92
      have h108 : EE G D G E := by subst h106; exact h93
      exact h108
    · have h111 : EE B D B E := h95
      have h112 : EE G D G E := by subst h110; exact h95
      exact h112
    · have h115 : EE B A B A := «cn:congruencereflexive» B A
      have h116 : EE A G A G := «cn:congruencereflexive» A G
      have h117 : EE B D B E := h95
      have h118 : EE A D A E := «lemma:congruencesymmetric» A E A D h92
      have h119 : EE D G E G := «axiom:5-line» A G A G B D B E h116 h117 h118 h114 h114 h115
      have h120 : EE G D G E := («lemma:congruenceflip» D G E G h119).1
      exact h120
    · have h123 : EE A B A B := «cn:congruencereflexive» A B
      have h124 : EE B G B G := «cn:congruencereflexive» B G
      have h125 : EE A D A E := h93
      have h126 : EE B D B E := h95
      have h127 : EE D G E G := «axiom:5-line» B G B G A D A E h124 h125 h126 h122 h122 h123
      have h128 : EE G D G E := («lemma:congruenceflip» D G E G h127).1
      exact h128
    · have h131 : EE A G A G := «cn:congruencereflexive» A G
      have h132 : EE G B G B := «cn:congruencereflexive» G B
      have h133 : EE A D A E := h93
      have h134 : EE B D B E := h95
      have h135 : EE G D G E := «lemma:interior5» A G B A G B D E h130 h130 h131 h132 h133 h134
      exact h135
  have h138 : EE B D B E := h95
  have h139 : EE D A E A := («lemma:congruenceflip» A D A E h93).1
  have h268 : F = G := by
    have hor : (A = G) ∨ (NE A G) := Classical.byCases (fun h : A = G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h141 | h193
    · have h142 : BE E G D := «axiom:betweennesssymmetry» D G E h85
      have h143 : EE E G D G := («lemma:doublereverse» G D G E h137).1
      have h144 : EE E B D B := («lemma:doublereverse» B D B E h138).1
      have h147 : NE G B := by
        intro h145
        have h146 : A = B := by subst h141; exact h145
        exact h1 h146
      have h148 : RR E G B := ⟨D, h142, h143, h144, h147⟩
      have h149 : BE E F C := «axiom:betweennesssymmetry» C F E h16
      have h150 : EE E F C F := («lemma:doublereverse» F E F C h17).2
      have h151 : EE E B C B := («lemma:doublereverse» B C B E h80).1
      have h182 : NE F B := by
        intro h152
        have h153 : EE A E A D := («lemma:congruenceflip» A E D A h91).2.2
        have h154 : NE B A := «lemma:inequalitysymmetric» A B h1
        have h155 : BE E A D := by subst h141; exact h142
        have h156 : EE E A D A := («lemma:congruenceflip» A E A D h153).1
        have h157 : EE E B D B := h144
        have h158 : NE A B := h1
        have h159 : RR E A B := ⟨D, h155, h156, h157, h158⟩
        have h160 : RR B A E := «lemma:8.2» E A B h159
        have h161 : BE E B C := by subst h152; exact h149
        have h162 : EE E B C B := h151
        have h163 : EE E A C A := h89
        have h164 : NE B A := h154
        have h165 : RR E B A := ⟨C, h161, h162, h163, h164⟩
        obtain ⟨J, h166⟩ := «lemma:extension» B A A B h164 h158
        have h167 : BE B A J := h166.1
        have h168 : RA B A J := «lemma:ray4» B J A (Or.inr (Or.inr (h167))) h164
        have h169 : RR E B J := «lemma:8.3» E B A J h165 h168
        have h170 : RR J B E := «lemma:8.2» E B J h169
        have h171 : CO A B J := Or.inr (Or.inr (Or.inr (Or.inl h167)))
        have h172 : RR E A B := h159
        have h173 : CO B A J := («lemma:collinearorder» A B J h171).1
        have h174 : RR B A E := «lemma:8.2» E A B h172
        have h175 : NE A J := («lemma:betweennotequal» B A J h167).1
        have h176 : NE J A := «lemma:inequalitysymmetric» A J h175
        have h177 : RR J A E := «lemma:collinearright» B A E J h174 h173 h176
        have h178 : RR J B E := h170
        have h179 : CO J A B := («lemma:collinearorder» A B J h171).2.2.1
        have h180 : A = B := «lemma:droppedperpendicularunique» J A E B h177 h178 h179
        have h181 : NE A B := h1
        exact h181 h180
      have h183 : RR E F B := ⟨C, h149, h150, h151, h182⟩
      have h184 : RR B G E := «lemma:8.2» E G B h148
      have h185 : RR B F E := «lemma:8.2» E F B h183
      have h186 : CO A B G := h84.2.1
      have h187 : CO A B F := h7.2.1
      have h188 : NE A B := h1
      have h189 : CO B G F := «lemma:collinear4» A B G F h186 h187 h188
      have h190 : G = F := «lemma:droppedperpendicularunique» B G E F h184 h185 h189
      have h191 : F = G := «lemma:equalitysymmetric» G F h190
      exact h191
    · have h266 : F = G := by
        have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h195 | h245
        · have h196 : NE F B := by subst h195; exact h1
          have h197 : EE E F C F := («lemma:congruenceflip» F E F C h17).1
          have h198 : EE E B C B := («lemma:doublereverse» B C B E h80).1
          have h199 : BE E F C := «axiom:betweennesssymmetry» C F E h16
          have h200 : RR E F B := ⟨C, h199, h197, h198, h196⟩
          have h201 : RR B F E := «lemma:8.2» E F B h200
          have h232 : NE B G := by
            intro h202
            have h203 : EE B E B D := «lemma:congruencesymmetric» B D B E h138
            have h204 : BE E G D := «axiom:betweennesssymmetry» D G E h85
            have h205 : BE E B D := by subst h202; exact h204
            have h206 : EE E B D B := («lemma:congruenceflip» B E B D h203).1
            have h207 : EE E A D A := «lemma:congruencesymmetric» D A E A h139
            have h208 : NE B A := «lemma:inequalitysymmetric» A B h1
            have h209 : RR E B A := ⟨D, h205, h206, h207, h208⟩
            have h210 : RR A B E := «lemma:8.2» E B A h209
            have h211 : BE E A C := by subst h195; exact h199
            have h212 : EE E A C A := h89
            have h213 : EE E B C B := h198
            have h214 : RR E A B := ⟨C, h211, h212, h213, h1⟩
            obtain ⟨K, h215⟩ := «lemma:extension» A B B A h1 h208
            have h216 : BE A B K := h215.1
            have h217 : RA A B K := «lemma:ray4» A K B (Or.inr (Or.inr (h216))) h1
            have h218 : RR E A K := «lemma:8.3» E A B K h214 h217
            have h219 : RR K A E := «lemma:8.2» E A K h218
            have h220 : CO B A K := Or.inr (Or.inr (Or.inr (Or.inl h216)))
            have h221 : RR E B A := h209
            have h222 : CO A B K := («lemma:collinearorder» B A K h220).1
            have h223 : RR A B E := «lemma:8.2» E B A h221
            have h224 : NE B K := («lemma:betweennotequal» A B K h216).1
            have h225 : NE K B := «lemma:inequalitysymmetric» B K h224
            have h226 : RR K B E := «lemma:collinearright» A B E K h223 h222 h225
            have h227 : RR K A E := h219
            have h228 : CO K B A := («lemma:collinearorder» B A K h220).2.2.1
            have h229 : B = A := «lemma:droppedperpendicularunique» K B E A h226 h227 h228
            have h230 : NE A B := h1
            have h231 : NE B A := «lemma:inequalitysymmetric» A B h230
            exact h231 h229
          have h233 : NE G B := «lemma:inequalitysymmetric» B G h232
          have h234 : EE E G D G := («lemma:doublereverse» G D G E h137).1
          have h235 : EE E B D B := («lemma:doublereverse» B D B E h138).1
          have h236 : BE E G D := «axiom:betweennesssymmetry» D G E h85
          have h237 : RR E G B := ⟨D, h236, h234, h235, h233⟩
          have h238 : RR B G E := «lemma:8.2» E G B h237
          have h239 : CO A B G := h84.2.1
          have h240 : CO F B G := by subst h195; exact h86
          have h241 : CO B G F := («lemma:collinearorder» F B G h240).2.1
          have h242 : G = F := «lemma:droppedperpendicularunique» B G E F h238 h201 h241
          have h243 : F = G := «lemma:equalitysymmetric» G F h242
          exact h243
        · have h246 : NE F A := «lemma:inequalitysymmetric» A F h245
          have h247 : EE E A C A := h89
          have h248 : EE E F C F := («lemma:doublereverse» F E F C h17).2
          have h249 : BE E F C := «axiom:betweennesssymmetry» C F E h16
          have h250 : RR E F A := ⟨C, h249, h248, h247, h246⟩
          have h251 : RR A F E := «lemma:8.2» E F A h250
          have h252 : BE E G D := «axiom:betweennesssymmetry» D G E h85
          have h253 : EE E G D G := («lemma:doublereverse» G D G E h137).1
          have h254 : EE E A D A := «lemma:congruencesymmetric» D A E A h139
          have h255 : NE G A := «lemma:inequalitysymmetric» A G h193
          have h256 : RR E G A := ⟨D, h252, h253, h254, h255⟩
          have h257 : RR A G E := «lemma:8.2» E G A h256
          have h258 : CO A B F := h7.2.1
          have h259 : CO A B G := h84.2.1
          have h260 : CO B A F := («lemma:collinearorder» A B F h258).1
          have h261 : CO B A G := («lemma:collinearorder» A B G h259).1
          have h262 : NE B A := «lemma:inequalitysymmetric» A B h1
          have h263 : CO A F G := «lemma:collinear4» B A F G h260 h261 h262
          have h264 : F = G := «lemma:droppedperpendicularunique» A F E G h251 h257 h263
          exact h264
      exact h266
  have h269 : EE B F B F := «cn:congruencereflexive» B F
  have h270 : EE A F A G := by subst h268; exact h96
  have h271 : CO A F B := («lemma:collinearorder» A B F h8).2.2.2.1
  have h272 : NE A B := h1
  have h273 : EE A F A G := h270
  have h274 : EE F B F B := «cn:congruencereflexive» F B
  have h275 : EE F B G B := by subst h268; exact h97
  have h276 : EE A C A D := («lemma:congruenceflip» C A D A h88).1
  have h277 : EE B C B D := («lemma:congruenceflip» C B D B h3).1
  have h278 : EE A B A B := «cn:congruencereflexive» A B
  have h279 : EE F C G D := «lemma:fiveline» A F B A G B C D h271 h273 h275 h276 h277 h278 h272
  have h280 : EE F C F D := by subst h268; exact h279
  have h281 : BE E F C := «axiom:betweennesssymmetry» C F E h16
  have h282 : BE E G D := «axiom:betweennesssymmetry» D G E h85
  have h283 : BE E F D := by subst h268; exact h282
  have h284 : RA F D C := ⟨E, h281, h283⟩
  have h285 : D = D := «cn:equalityreflexive» D
  have h290 : NE F D := by
    intro h286
    have h287 : CO A B F := («lemma:collinearorder» A F B h271).2.2.2.1
    have h288 : CO A B D := by subst h286; exact h8
    have h289 : NC A B D := h84.2.2
    exact nc_co_false h289 h288
  have h291 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl h285)) h290
  have h292 : C = D := «lemma:layoffunique» F D C D h284 h291 h280
  exact h292

end Euclid
