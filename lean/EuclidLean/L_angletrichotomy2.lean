import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_outerconnectivity
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop23C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angletrichotomy2» (A B C D E F : 𝕄) (h1 : NC A B C) (h2 : NC D E F) (h3 : ¬(EA A B C D E F)) (h4 : ¬(AO D E F A B C)) :
    AO A B C D E F := by
  have h8 : NE B A := by
    intro h5
    have h6 : A = B := «lemma:equalitysymmetric» B A h5
    have h7 : CO A B C := Or.inl h6
    exact nc_co_false h1 h7
  have h11 : NE B C := by
    intro h9
    have h10 : CO A B C := Or.inr (Or.inr (Or.inl h9))
    exact nc_co_false h1 h10
  have h14 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h12
      have h13 : CO A B C := («lemma:collinearorder» B A C h12).1
      exact nc_co_false h1 h13
    exact nc_of_not_co hf
  obtain ⟨G, J, h15⟩ := «proposition:23C» B A D E F C h8 h2 h14
  have h16 : RA B A J := h15.1
  have h17 : EA G B J D E F := h15.2.1
  have h18 : SS G C B A := h15.2.2
  obtain ⟨v1_X, v2_U, v3_V, h19'⟩ := id h18
  have h19 : NC B A G := h19'.2.2.2.2.1
  have h22 : NE B G := by
    intro h20
    have h21 : CO B A G := Or.inr (Or.inl h20)
    exact nc_co_false h19 h21
  have h25 : NE A G := by
    intro h23
    have h24 : CO B A G := Or.inr (Or.inr (Or.inl h23))
    exact nc_co_false h19 h24
  have h26 : EA D E F G B J := «lemma:equalanglessymmetric» G B J D E F h17
  have h27 : RA B J A := «lemma:ray5» B A J h16
  have h28 : G = G := «cn:equalityreflexive» G
  have h29 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h28)) h22
  have h30 : EA D E F G B A := «lemma:equalangleshelper» D E F G B J G A h26 h29 h27
  have h31 : NC G B A := «lemma:equalanglesNC» D E F G B A h30
  have h34 : NC A B G := by
    have hf : (CO A B G) → False := by
      intro h32
      have h33 : CO B A G := («lemma:collinearorder» A B G h32).1
      exact nc_co_false h19 h33
    exact nc_of_not_co hf
  have h35 : EA G B A D E F := «lemma:equalanglessymmetric» D E F G B A h30
  have h36 : EA A B G G B A := «lemma:ABCequalsCBA» A B G h34
  have h37 : EA A B G D E F := «lemma:equalanglestransitive» A B G G B A D E F h36 h35
  have h41 : NC A B G := by
    have hf : (CO A B G) → False := by
      intro h39
      have h40 : CO G B A := («lemma:collinearorder» A B G h39).2.2.2.2
      exact nc_co_false h31 h40
    exact nc_of_not_co hf
  have h45 : NE G A := by
    intro h42
    have h43 : A = G := «lemma:equalitysymmetric» G A h42
    have h44 : CO A B G := Or.inr (Or.inl h43)
    exact nc_co_false h34 h44
  obtain ⟨P, h46⟩ := «lemma:extension» G A G A h45 h45
  have h47 : BE G A P := h46.1
  have h48 : A = A := «cn:equalityreflexive» A
  have h49 : CO B A A := Or.inr (Or.inr (Or.inl h48))
  have h52 : NC B A G := by
    have hf : (CO B A G) → False := by
      intro h50
      have h51 : CO G B A := («lemma:collinearorder» B A G h50).2.2.1
      exact nc_co_false h31 h51
    exact nc_of_not_co hf
  have h53 : SS C G B A := («lemma:samesidesymmetric» G C B A h18).1
  have h54 : OS G B A P := ⟨A, h47, h49, h52⟩
  have h55 : OS C B A P := «lemma:planeseparation» C G B A P h53 h54
  obtain ⟨R, h56⟩ := id h55
  have h57 : BE C R P := h56.1
  have h58 : BE P R C := «axiom:betweennesssymmetry» C R P h57
  have h59 : NC B A C := h14
  have h463 : AO A B C D E F := by
    have hor : (OS G B C A) ∨ (¬(OS G B C A)) := Classical.byCases (fun h : OS G B C A => Or.inl h) (fun h => Or.inr h)
    rcases hor with h61 | h164
    · obtain ⟨H, h62⟩ := id h61
      have h63 : BE G H A := h62.1
      have h64 : CO B C H := h62.2.1
      have h65 : BE A H G := «axiom:betweennesssymmetry» G H A h63
      have h66 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h48)) h8
      have h67 : RA B G G := h29
      have h79 : NC A B H := by
        have hf : (CO A B H) → False := by
          intro h68
          have h73 : NE B H := by
            intro h69
            have h70 : BE A B G := by subst h69; exact h65
            have h71 : CO A B G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h70))))
            have h72 : CO G B A := («lemma:collinearorder» A B G h71).2.2.2.2
            exact nc_co_false h31 h72
          have h74 : NE H B := «lemma:inequalitysymmetric» B H h73
          have h75 : CO H B A := («lemma:collinearorder» A B H h68).2.2.2.2
          have h76 : CO H B C := («lemma:collinearorder» B C H h64).2.2.1
          have h77 : CO B A C := «lemma:collinear4» H B A C h75 h76 h74
          have h78 : CO A B C := («lemma:collinearorder» B A C h77).1
          exact nc_co_false h1 h78
        exact nc_of_not_co hf
      have h80 : EA A B H A B H := «lemma:equalanglesreflexive» A B H h79
      have h81 : AO A B H A B G := ⟨A, H, G, h65, h66, h67, h80⟩
      have h82 : EA G B A A B G := «lemma:ABCequalsCBA» G B A h31
      have h83 : AO A B H G B A := «lemma:angleorderrespectscongruence» A B H A B G G B A h81 h82
      have h86 : NC H B A := by
        have hf : (CO H B A) → False := by
          intro h84
          have h85 : CO A B H := («lemma:collinearorder» H B A h84).2.2.2.2
          exact nc_co_false h79 h85
        exact nc_of_not_co hf
      have h87 : EA H B A A B H := «lemma:ABCequalsCBA» H B A h86
      have h88 : AO H B A G B A := «lemma:angleorderrespectscongruence2» A B H G B A H B A h83 h87
      have h89 : AO H B A D E F := «lemma:angleorderrespectscongruence» H B A G B A D E F h88 h30
      have h90 : EA A B H H B A := «lemma:ABCequalsCBA» A B H h79
      have h91 : AO A B H D E F := «lemma:angleorderrespectscongruence2» H B A D E F A B H h89 h90
      have h92 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h48)) h8
      have h93 : SS G C B A := h15.2.2
      have h94 : SS C G B A := («lemma:samesidesymmetric» G C B A h93).1
      have h95 : BE A H G := h65
      have h96 : RA A G H := «lemma:ray4» A H G (Or.inl h95) h25
      have h97 : A = A := «cn:equalityreflexive» A
      have h98 : CO B A A := Or.inr (Or.inr (Or.inl h97))
      have h99 : SS C H B A := «lemma:sameside2» C G B A A H h94 h98 h96
      have h109 : ¬(BE C B H) := by
        intro h100
        have h101 : B = B := «cn:equalityreflexive» B
        have h102 : CO B A B := Or.inr (Or.inl h101)
        have h103 : OS C B A H := ⟨B, h100, h102, h59⟩
        have h104 : OS H B A C := «lemma:oppositesidesymmetric» C B A H h103
        have h105 : OS C B A C := «lemma:planeseparation» C H B A C h99 h104
        obtain ⟨M, h106⟩ := id h105
        have h107 : BE C M C := h106.1
        have h108 : ¬(BE C M C) := «axiom:betweennessidentity» C M
        exact h108 h107
      have h110 : CO B C H := h62.2.1
      have h111 : (B = C) ∨ (B = H) ∨ (C = H) ∨ (BE C B H) ∨ (BE B C H) ∨ (BE B H C) := h110
      have h159 : RA B C H := by
        rcases h111 with h113 | h119 | h128 | h146 | h151 | h155
        · have h114 : CO A B C := Or.inr (Or.inr (Or.inl h113))
          have h117 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h115
              have h116 : NC A B C := h1
              exact nc_co_false h116 h114
            exact Classical.byContradiction hf
          exact h117
        · have h120 : CO B H A := Or.inl h119
          have h126 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h121
              have h125 : NC B H A := by
                have hf : (CO B H A) → False := by
                  intro h122
                  have h123 : CO H B A := («lemma:collinearorder» B H A h122).1
                  have h124 : NC H B A := h86
                  exact nc_co_false h124 h123
                exact nc_of_not_co hf
              exact nc_co_false h125 h120
            exact Classical.byContradiction hf
          exact h126
        · have h129 : H = H := «cn:equalityreflexive» H
          have h144 : RA B C H := by
            have hor : (B = H) ∨ (NE B H) := Classical.byCases (fun h : B = H => Or.inl h) (fun h => Or.inr h)
            rcases hor with h131 | h140
            · have h132 : CO B H A := Or.inl h131
              have h138 : RA B C H := by
                have hf : (¬(RA B C H)) → False := by
                  intro h133
                  have h137 : NC B H A := by
                    have hf : (CO B H A) → False := by
                      intro h134
                      have h135 : CO H B A := («lemma:collinearorder» B H A h134).1
                      have h136 : NC H B A := h86
                      exact nc_co_false h136 h135
                    exact nc_of_not_co hf
                  exact nc_co_false h137 h132
                exact Classical.byContradiction hf
              exact h138
            · have h141 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl h129)) h140
              have h142 : RA B C H := by subst h128; exact h141
              exact h142
          exact h144
        · have h149 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h147
              have h148 : ¬(BE C B H) := h109
              exact h148 h146
            exact Classical.byContradiction hf
          exact h149
        · have h152 : NE B C := («lemma:betweennotequal» B C H h151).2.1
          have h153 : RA B C H := «lemma:ray4» B H C (Or.inr (Or.inr (h151))) h152
          exact h153
        · have h156 : NE B C := («lemma:betweennotequal» B H C h155).2.2
          have h157 : RA B C H := «lemma:ray4» B H C (Or.inl h155) h156
          exact h157
      have h160 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h1
      have h161 : EA A B C A B H := «lemma:equalangleshelper» A B C A B C A H h160 h92 h159
      have h162 : AO A B C D E F := «lemma:angleorderrespectscongruence2» A B H D E F A B C h91 h161
      exact h162
    · have h165 : CO B A R := h56.2.1
      have h166 : (B = A) ∨ (B = R) ∨ (A = R) ∨ (BE A B R) ∨ (BE B A R) ∨ (BE B R A) := h165
      have h461 : AO A B C D E F := by
        rcases h166 with h168 | h173 | h221 | h251 | h327 | h399
        · have h171 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h169
              have h170 : NE B A := h8
              exact h170 h168
            exact Classical.byContradiction hf
          exact h171
        · have h174 : BE G A P := h46.1
          have h175 : BE C R P := «axiom:betweennesssymmetry» P R C h58
          have h190 : NC C P G := by
            have hf : (CO C P G) → False := by
              intro h176
              have h177 : CO C R P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h175))))
              have h178 : CO C B P := by subst h173; exact h177
              have h179 : CO G A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h174))))
              have h180 : CO G P A := («lemma:collinearorder» G A P h179).2.2.2.1
              have h181 : CO G P C := («lemma:collinearorder» C P G h176).2.2.2.2
              have h182 : NE G P := («lemma:betweennotequal» G A P h174).2.2
              have h183 : CO P C A := «lemma:collinear4» G P C A h181 h180 h182
              have h184 : CO P C B := («lemma:collinearorder» C B P h178).2.2.1
              have h185 : NE C P := («lemma:betweennotequal» C R P h175).2.2
              have h186 : NE P C := «lemma:inequalitysymmetric» C P h185
              have h187 : CO C A B := «lemma:collinear4» P C A B h183 h184 h186
              have h188 : CO A B C := («lemma:collinearorder» C A B h187).2.1
              have h189 : NC A B C := h1
              exact nc_co_false h189 h188
            exact nc_of_not_co hf
          obtain ⟨Q, h191⟩ := «postulate:Pasch-inner» C R P G A h175 h174 h190
          have h192 : BE C Q A := h191.1
          have h193 : BE G Q R := h191.2
          have h194 : BE G Q B := by subst h173; exact h193
          have h195 : BE B Q G := «axiom:betweennesssymmetry» G Q B h194
          have h196 : NE B Q := («lemma:betweennotequal» B Q G h195).2.1
          have h197 : NE B G := («lemma:betweennotequal» B Q G h195).2.2
          have h198 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr (h195))) h196
          have h199 : RA B G Q := «lemma:ray5» B Q G h198
          have h200 : Q = Q := «cn:equalityreflexive» Q
          have h201 : A = A := «cn:equalityreflexive» A
          have h202 : C = C := «cn:equalityreflexive» C
          have h203 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h201)) h8
          have h204 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h202)) h11
          have h205 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h28)) h197
          have h206 : RA B Q Q := «lemma:ray4» B Q Q (Or.inr (Or.inl h200)) h196
          have h207 : NC A B G := h34
          have h208 : EE A Q A Q := «cn:congruencereflexive» A Q
          have h209 : EE B Q B Q := «cn:congruencereflexive» B Q
          have h210 : EE B A B A := «cn:congruencereflexive» B A
          have h211 : EA A B G A B Q := ⟨A, Q, A, Q, h203, h199, h203, h206, h210, h209, h208, h207⟩
          have h212 : BE A Q C := «axiom:betweennesssymmetry» C Q A h192
          have h213 : AO A B G A B C := ⟨A, Q, C, h212, h203, h204, h211⟩
          have h214 : EA A B G D E F := h37
          have h215 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h214
          have h216 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h213 h215
          have h219 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h217
              have h218 : ¬(AO D E F A B C) := h4
              exact h218 h216
            exact Classical.byContradiction hf
          exact h219
        · have h249 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h222
              have h223 : BE P A G := «axiom:betweennesssymmetry» G A P h47
              have h224 : BE P A C := by subst h221; exact h58
              have h225 : G = G := «cn:equalityreflexive» G
              have h226 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h225)) h22
              have h227 : A = A := «cn:equalityreflexive» A
              have h228 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h227)) h8
              have h229 : C = C := «cn:equalityreflexive» C
              have h230 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h229)) h11
              have h231 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h37
              have h237 : ¬(BE A G C) := by
                intro h232
                have h233 : EA A B G A B G := «lemma:equalanglesreflexive» A B G h41
                have h234 : AO A B G A B C := ⟨A, G, C, h232, h228, h230, h233⟩
                have h235 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h234 h231
                have h236 : ¬(AO D E F A B C) := h4
                exact h236 h235
              have h242 : ¬(BE A C G) := by
                intro h238
                have h239 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h1
                have h240 : AO A B C A B G := ⟨A, C, G, h238, h228, h226, h239⟩
                have h241 : AO A B C D E F := «lemma:angleorderrespectscongruence» A B C A B G D E F h240 h231
                exact h222 h241
              have h243 : C = G := «lemma:outerconnectivity» P A C G h224 h223 h242 h237
              have h244 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h1
              have h245 : EA A B G A B C := by subst h243; exact h244
              have h246 : EA A B C A B G := «lemma:equalanglessymmetric» A B G A B C h245
              have h247 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F h246 h37
              have h248 : EA A B C D E F := h247
              exact h3 h248
            exact Classical.byContradiction hf
          exact h249
        · have h252 : BE R B A := «axiom:betweennesssymmetry» A B R h251
          have h253 : BE C R P := h56.1
          have h254 : BE A B R := «axiom:betweennesssymmetry» R B A h252
          have h272 : NC C P A := by
            have hf : (CO C P A) → False := by
              intro h255
              have h256 : CO C R P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h253))))
              have h257 : CO C P R := («lemma:collinearorder» C R P h256).2.2.2.1
              have h258 : NE C P := («lemma:betweennotequal» C R P h253).2.2
              have h259 : CO P A R := «lemma:collinear4» C P A R h255 h257 h258
              have h260 : CO R B A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h252))))
              have h261 : CO R A B := («lemma:collinearorder» R B A h260).2.2.2.1
              have h262 : CO R A P := («lemma:collinearorder» P A R h259).2.2.2.2
              have h263 : NE R A := («lemma:betweennotequal» R B A h252).2.2
              have h264 : CO A B P := «lemma:collinear4» R A B P h261 h262 h263
              have h265 : CO P A B := («lemma:collinearorder» A B P h264).2.2.1
              have h266 : CO G A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
              have h267 : CO P A G := («lemma:collinearorder» G A P h266).2.2.2.2
              have h268 : NE A P := («lemma:betweennotequal» G A P h47).1
              have h269 : NE P A := «lemma:inequalitysymmetric» A P h268
              have h270 : CO A B G := «lemma:collinear4» P A B G h265 h267 h269
              have h271 : NC A B G := h34
              exact nc_co_false h271 h270
            exact nc_of_not_co hf
          obtain ⟨M, h273⟩ := «postulate:Pasch-outer» A B R C P h254 h253 h272
          have h274 : BE A M P := h273.1
          have h275 : BE C B M := h273.2
          have h276 : BE G A P := h46.1
          have h277 : BE P A G := «axiom:betweennesssymmetry» G A P h276
          have h278 : BE P M A := «axiom:betweennesssymmetry» A M P h274
          have h279 : BE M A G := «lemma:3.6a» P M A G h278 h277
          have h280 : BE G A M := «axiom:betweennesssymmetry» M A G h279
          have h297 : NC C M G := by
            have hf : (CO C M G) → False := by
              intro h281
              have h282 : BE P M A := «axiom:betweennesssymmetry» A M P h274
              have h283 : BE P A G := «axiom:betweennesssymmetry» G A P h276
              have h284 : BE P M G := «lemma:3.6b» P M A G h282 h283
              have h285 : CO P M G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h284))))
              have h286 : CO M G P := («lemma:collinearorder» P M G h285).2.1
              have h287 : CO M G C := («lemma:collinearorder» C M G h281).2.1
              have h288 : NE M G := («lemma:betweennotequal» P M G h284).1
              have h289 : CO G P C := «lemma:collinear4» M G P C h286 h287 h288
              have h290 : CO P A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h283))))
              have h291 : CO G P A := («lemma:collinearorder» P A G h290).2.2.1
              have h292 : NE P G := («lemma:betweennotequal» P M G h284).2.2
              have h293 : NE G P := «lemma:inequalitysymmetric» P G h292
              have h294 : CO P C A := «lemma:collinear4» G P C A h289 h291 h293
              have h295 : CO C P A := («lemma:collinearorder» P C A h294).1
              have h296 : NC C P A := h272
              exact nc_co_false h296 h295
            exact nc_of_not_co hf
          obtain ⟨Q, h298⟩ := «postulate:Pasch-inner» C B M G A h275 h280 h297
          have h299 : BE C Q A := h298.1
          have h300 : BE G Q B := h298.2
          have h301 : BE B Q G := «axiom:betweennesssymmetry» G Q B h300
          have h302 : NE B Q := («lemma:betweennotequal» B Q G h301).2.1
          have h303 : NE B G := («lemma:betweennotequal» B Q G h301).2.2
          have h304 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr (h301))) h302
          have h305 : RA B G Q := «lemma:ray5» B Q G h304
          have h306 : Q = Q := «cn:equalityreflexive» Q
          have h307 : A = A := «cn:equalityreflexive» A
          have h308 : C = C := «cn:equalityreflexive» C
          have h309 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h307)) h8
          have h310 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h308)) h11
          have h311 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h28)) h303
          have h312 : RA B Q Q := «lemma:ray4» B Q Q (Or.inr (Or.inl h306)) h302
          have h313 : NC A B G := h34
          have h314 : EE A Q A Q := «cn:congruencereflexive» A Q
          have h315 : EE B Q B Q := «cn:congruencereflexive» B Q
          have h316 : EE B A B A := «cn:congruencereflexive» B A
          have h317 : EA A B G A B Q := ⟨A, Q, A, Q, h309, h305, h309, h312, h316, h315, h314, h313⟩
          have h318 : BE A Q C := «axiom:betweennesssymmetry» C Q A h299
          have h319 : AO A B G A B C := ⟨A, Q, C, h318, h309, h310, h317⟩
          have h320 : EA A B G D E F := h37
          have h321 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h320
          have h322 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h319 h321
          have h325 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h323
              have h324 : ¬(AO D E F A B C) := h4
              exact h324 h322
            exact Classical.byContradiction hf
          exact h325
        · have h341 : NC P C B := by
            have hf : (CO P C B) → False := by
              intro h328
              have h329 : CO B A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h327))))
              have h330 : CO P R C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h58))))
              have h331 : CO P C R := («lemma:collinearorder» P R C h330).2.2.2.1
              have h332 : NE P C := («lemma:betweennotequal» P R C h58).2.2
              have h333 : CO C B R := «lemma:collinear4» P C B R h328 h331 h332
              have h334 : CO R B C := («lemma:collinearorder» C B R h333).2.2.2.2
              have h335 : CO R B A := («lemma:collinearorder» B A R h329).2.2.1
              have h336 : NE B R := («lemma:betweennotequal» B A R h327).2.2
              have h337 : NE R B := «lemma:inequalitysymmetric» B R h336
              have h338 : CO B C A := «lemma:collinear4» R B C A h334 h335 h337
              have h339 : CO A B C := («lemma:collinearorder» B C A h338).2.2.1
              have h340 : NC A B C := h1
              exact nc_co_false h340 h339
            exact nc_of_not_co hf
          obtain ⟨Q, h342⟩ := «postulate:Pasch-outer» B A R P C h327 h58 h341
          have h343 : BE B Q C := h342.1
          have h344 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h343)))))
          have h359 : NE G Q := by
            intro h345
            have h346 : BE B G C := by subst h345; exact h343
            have h347 : RA B C G := «lemma:ray4» B G C (Or.inl h346) h11
            have h348 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h48)) h8
            have h349 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h28)) h22
            have h350 : EE A G A G := «cn:congruencereflexive» A G
            have h351 : EE B G B G := «cn:congruencereflexive» B G
            have h352 : EE B A B A := «cn:congruencereflexive» B A
            have h353 : NC A B G := h34
            have h354 : EA A B G A B C := ⟨A, G, A, G, h348, h349, h348, h347, h352, h351, h350, h353⟩
            have h355 : EA A B C A B G := «lemma:equalanglessymmetric» A B G A B C h354
            have h356 : EA A B G D E F := h37
            have h357 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F h355 h356
            have h358 : ¬(EA A B C D E F) := h3
            exact h358 h357
          have h377 : NC B C G := by
            have hf : (CO B C G) → False := by
              intro h360
              have h361 : BE P A Q := h342.2
              have h362 : BE P A G := «axiom:betweennesssymmetry» G A P h47
              have h363 : RA A G Q := ⟨P, h361, h362⟩
              have h364 : CO A G Q := «lemma:rayimpliescollinear» A G Q h363
              have h365 : CO C B G := («lemma:collinearorder» B C G h360).1
              have h366 : CO C B Q := («lemma:collinearorder» B C Q h344).1
              have h367 : NE B C := («lemma:betweennotequal» B Q C h343).2.2
              have h368 : NE C B := «lemma:inequalitysymmetric» B C h367
              have h369 : B = B := «cn:equalityreflexive» B
              have h370 : CO C B B := Or.inr (Or.inr (Or.inl h369))
              have h371 : CO G Q B := «lemma:collinear5» C B G Q B h368 h365 h366 h370
              have h372 : CO Q G B := («lemma:collinearorder» G Q B h371).1
              have h373 : CO Q G A := («lemma:collinearorder» A G Q h364).2.2.2.2
              have h374 : NE Q G := «lemma:inequalitysymmetric» G Q h359
              have h375 : CO G B A := «lemma:collinear4» Q G B A h372 h373 h374
              have h376 : CO A B G := («lemma:collinearorder» G B A h375).2.2.2.2
              exact nc_co_false h34 h376
            exact nc_of_not_co hf
          have h381 : ¬(BE A Q G) := by
            intro h378
            have h379 : BE G Q A := «axiom:betweennesssymmetry» A Q G h378
            have h380 : OS G B C A := ⟨Q, h379, h344, h377⟩
            exact h164 h380
          have h382 : RA B C Q := «lemma:ray4» B Q C (Or.inl h343) h11
          have h383 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h48)) h8
          have h389 : ¬(BE A G Q) := by
            intro h384
            have h385 : EA A B G A B G := «lemma:equalanglesreflexive» A B G h41
            have h386 : AO A B G A B C := ⟨A, G, Q, h384, h383, h382, h385⟩
            have h387 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h37
            have h388 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h386 h387
            exact h4 h388
          have h390 : BE P A Q := h342.2
          have h391 : BE P A G := «axiom:betweennesssymmetry» G A P h47
          have h392 : ¬(BE A G Q) := h389
          have h393 : ¬(BE A Q G) := h381
          have h394 : G = Q := «lemma:outerconnectivity» P A G Q h391 h390 h392 h393
          have h397 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h395
              have h396 : NE G Q := h359
              exact h396 h394
            exact Classical.byContradiction hf
          exact h397
        · have h459 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h400
              have h401 : BE P A G := «axiom:betweennesssymmetry» G A P h47
              have h402 : BE B R A := h399
              have h410 : NC P G B := by
                have hf : (CO P G B) → False := by
                  intro h403
                  have h404 : CO P A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h401))))
                  have h405 : CO P G A := («lemma:collinearorder» P A G h404).2.2.2.1
                  have h406 : NE P G := («lemma:betweennotequal» P A G h401).2.2
                  have h407 : CO G B A := «lemma:collinear4» P G B A h403 h405 h406
                  have h408 : CO A B G := («lemma:collinearorder» G B A h407).2.2.2.2
                  have h409 : NC A B G := h34
                  exact nc_co_false h409 h408
                exact nc_of_not_co hf
              obtain ⟨Q, h411⟩ := «postulate:Pasch-outer» B R A P G h402 h401 h410
              have h412 : BE B Q G := h411.1
              have h413 : NE B Q := («lemma:betweennotequal» B Q G h412).2.1
              have h414 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr (h412))) h413
              have h423 : ¬(BE R C Q) := by
                intro h415
                have h416 : RA B A R := «lemma:ray4» B R A (Or.inl h402) h8
                have h417 : RA B G Q := «lemma:ray4» B Q G (Or.inl h412) h22
                have h418 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h1
                have h419 : AO A B C A B G := ⟨R, C, Q, h415, h416, h417, h418⟩
                have h420 : EA A B G D E F := h37
                have h421 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h420
                have h422 : AO A B C D E F := «lemma:angleorderrespectscongruence» A B C A B G D E F h419 h421
                exact h400 h422
              have h442 : ¬(BE R Q C) := by
                intro h424
                have h425 : A = A := «cn:equalityreflexive» A
                have h426 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h425)) h8
                have h427 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr (h412))) h413
                have h428 : G = G := «cn:equalityreflexive» G
                have h429 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h428)) h22
                have h430 : EE B A B A := «cn:congruencereflexive» B A
                have h431 : EE B G B G := «cn:congruencereflexive» B G
                have h432 : EE A G A G := «cn:congruencereflexive» A G
                have h433 : NC A B G := h34
                have h434 : EA A B G A B Q := ⟨A, G, A, G, h426, h429, h426, h427, h430, h431, h432, h433⟩
                have h435 : RA B A R := «lemma:ray4» B R A (Or.inl h402) h8
                have h436 : C = C := «cn:equalityreflexive» C
                have h437 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h436)) h11
                have h438 : AO A B G A B C := ⟨R, Q, C, h424, h435, h437, h434⟩
                have h439 : EA D E F A B G := «lemma:equalanglessymmetric» A B G D E F h37
                have h440 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h438 h439
                have h441 : ¬(AO D E F A B C) := h4
                exact h441 h440
              have h443 : BE P R Q := h411.2
              have h444 : BE P R C := h58
              have h445 : Q = C := «lemma:outerconnectivity» P R Q C h443 h444 h442 h423
              have h446 : C = C := «cn:equalityreflexive» C
              have h447 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h446)) h11
              have h448 : RA B C G := by subst h445; exact h414
              have h449 : A = A := «cn:equalityreflexive» A
              have h450 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h449)) h8
              have h451 : G = G := «cn:equalityreflexive» G
              have h452 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl h451)) h22
              have h453 : EE B A B A := «cn:congruencereflexive» B A
              have h454 : EE B G B G := «cn:congruencereflexive» B G
              have h455 : EE A G A G := «cn:congruencereflexive» A G
              have h456 : EA A B C A B G := ⟨A, G, A, G, h450, h448, h450, h452, h453, h454, h455, h1⟩
              have h457 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F h456 h37
              have h458 : EA A B C D E F := h457
              exact h3 h458
            exact Classical.byContradiction hf
          exact h459
      exact h461
  exact h463

end Euclid
