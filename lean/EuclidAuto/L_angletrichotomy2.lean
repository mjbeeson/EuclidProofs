import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_sameside2
import EuclidAuto.Prop23C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angletrichotomy2» (A B C D E F : 𝕄) (h1 : NC A B C) (h2 : NC D E F) (h3 : ¬(EA A B C D E F)) (h4 : ¬(AO D E F A B C)) :
    AO A B C D E F := by
  have h8 : NE B A := by
    intro h5
    have h7 : CO A B C := Or.inl (show A = B by bk)
    exact nc_co_false h1 h7
  have h11 : NE B C := by
    intro h9
    have h10 : CO A B C := Or.inr (Or.inr (Or.inl h9))
    exact nc_co_false h1 h10
  have h14 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h12
      exact nc_co_false h1 (show CO A B C by bk)
    exact nc_of_not_co hf
  obtain ⟨G, J, h15⟩ := «proposition:23C» B A D E F C h8 h2 h14
  obtain ⟨v1_X, v2_U, v3_V, h19'⟩ := (show SS G C B A by bk)
  have h19 : NC B A G := h19'.2.2.2.2.1
  have h22 : NE B G := by
    intro h20
    have h21 : CO B A G := Or.inr (Or.inl h20)
    exact nc_co_false h19 h21
  have h25 : NE A G := by
    intro h23
    have h24 : CO B A G := Or.inr (Or.inr (Or.inl h23))
    exact nc_co_false h19 h24
  have h27 : RA B J A := «lemma:ray5» B A J (by bk)
  have h29 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) h22
  have h30 : EA D E F G B A := «lemma:equalangleshelper» D E F G B J G A (by bk) h29 h27
  have h31 : NC G B A := «lemma:equalanglesNC» D E F G B A h30
  have h34 : NC A B G := by
    have hf : (CO A B G) → False := by
      intro h32
      exact nc_co_false h19 (show CO B A G by bk)
    exact nc_of_not_co hf
  have h37 : EA A B G D E F := «lemma:equalanglestransitive» A B G G B A D E F (by bk) (by bk)
  have h41 : NC A B G := by
    have hf : (CO A B G) → False := by
      intro h39
      exact nc_co_false h31 (show CO G B A by bk)
    exact nc_of_not_co hf
  have h45 : NE G A := by
    intro h42
    have h44 : CO A B G := Or.inr (Or.inl (show A = G by bk))
    exact nc_co_false h34 h44
  obtain ⟨P, h46⟩ := «lemma:extension» G A G A h45 h45
  have h49 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h52 : NC B A G := by
    have hf : (CO B A G) → False := by
      intro h50
      exact nc_co_false h31 (show CO G B A by bk)
    exact nc_of_not_co hf
  have h54 : OS G B A P := ⟨A, (show BE G A P by bk), h49, h52⟩
  have h55 : OS C B A P := «lemma:planeseparation» C G B A P (by bk) h54
  obtain ⟨R, h56⟩ := id h55
  have h463 : AO A B C D E F := by
    have hor : (OS G B C A) ∨ (¬(OS G B C A)) := Classical.byCases (fun h : OS G B C A => Or.inl h) (fun h => Or.inr h)
    rcases hor with h61 | h164
    · obtain ⟨H, h62⟩ := id h61
      have h66 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
      have h79 : NC A B H := by
        have hf : (CO A B H) → False := by
          intro h68
          have h73 : NE B H := by
            intro h69
            have h70 : BE A B G := by have hr := (show BE A H G by bk); subst h69; exact hr
            have h71 : CO A B G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h70))))
            exact nc_co_false h31 (show CO G B A by bk)
          have h77 : CO B A C := «lemma:collinear4» H B A C (by bk) (by bk) (by bk)
          exact nc_co_false h1 (show CO A B C by bk)
        exact nc_of_not_co hf
      have h81 : AO A B H A B G := ⟨A, H, G, (show BE A H G by bk), h66, (show RA B G G by bk), (show EA A B H A B H by bk)⟩
      have h83 : AO A B H G B A := «lemma:angleorderrespectscongruence» A B H A B G G B A h81 (by bk)
      have h86 : NC H B A := by
        have hf : (CO H B A) → False := by
          intro h84
          exact nc_co_false h79 (show CO A B H by bk)
        exact nc_of_not_co hf
      have h88 : AO H B A G B A := «lemma:angleorderrespectscongruence2» A B H G B A H B A h83 (by bk)
      have h89 : AO H B A D E F := «lemma:angleorderrespectscongruence» H B A G B A D E F h88 h30
      have h91 : AO A B H D E F := «lemma:angleorderrespectscongruence2» H B A D E F A B H h89 (by bk)
      have h92 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
      have h96 : RA A G H := «lemma:ray4» A H G (Or.inl (show BE A H G by bk)) h25
      have h98 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
      have h99 : SS C H B A := «lemma:sameside2» C G B A A H (by bk) h98 h96
      have h109 : ¬(BE C B H) := by
        intro h100
        have h102 : CO B A B := Or.inr (Or.inl (show B = B by bk))
        have h103 : OS C B A H := ⟨B, h100, h102, (show NC B A C by bk)⟩
        have h104 : OS H B A C := «lemma:oppositesidesymmetric» C B A H h103
        have h105 : OS C B A C := «lemma:planeseparation» C H B A C h99 h104
        obtain ⟨M, h106⟩ := id h105
        have h108 : ¬(BE C M C) := «axiom:betweennessidentity» C M
        exact h108 (show BE C M C by bk)
      have h111 : (B = C) ∨ (B = H) ∨ (C = H) ∨ (BE C B H) ∨ (BE B C H) ∨ (BE B H C) := (show CO B C H by bk)
      have h159 : RA B C H := by
        rcases h111 with h113 | h119 | h128 | h146 | h151 | h155
        · have h114 : CO A B C := Or.inr (Or.inr (Or.inl h113))
          have h117 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h115
              exact nc_co_false (show NC A B C by bk) h114
            exact Classical.byContradiction hf
          exact h117
        · have h120 : CO B H A := Or.inl h119
          have h126 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h121
              have h125 : NC B H A := by
                have hf : (CO B H A) → False := by
                  intro h122
                  exact nc_co_false (show NC H B A by bk) (show CO H B A by bk)
                exact nc_of_not_co hf
              exact nc_co_false h125 h120
            exact Classical.byContradiction hf
          exact h126
        · have h144 : RA B C H := by
            have hor : (B = H) ∨ (NE B H) := Classical.byCases (fun h : B = H => Or.inl h) (fun h => Or.inr h)
            rcases hor with h131 | h140
            · have h132 : CO B H A := Or.inl h131
              have h138 : RA B C H := by
                have hf : (¬(RA B C H)) → False := by
                  intro h133
                  have h137 : NC B H A := by
                    have hf : (CO B H A) → False := by
                      intro h134
                      exact nc_co_false (show NC H B A by bk) (show CO H B A by bk)
                    exact nc_of_not_co hf
                  exact nc_co_false h137 h132
                exact Classical.byContradiction hf
              exact h138
            · have h141 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl (show H = H by bk))) h140
              have h142 : RA B C H := by subst h128; exact h141
              exact h142
          exact h144
        · have h149 : RA B C H := by
            have hf : (¬(RA B C H)) → False := by
              intro h147
              exact (show ¬(BE C B H) by bk) h146
            exact Classical.byContradiction hf
          exact h149
        · have h153 : RA B C H := «lemma:ray4» B H C (Or.inr (Or.inr (h151))) (by bk)
          exact h153
        · have h157 : RA B C H := «lemma:ray4» B H C (Or.inl h155) (by bk)
          exact h157
      have h161 : EA A B C A B H := «lemma:equalangleshelper» A B C A B C A H (by bk) h92 h159
      have h162 : AO A B C D E F := «lemma:angleorderrespectscongruence2» A B H D E F A B C h91 h161
      exact h162
    · have h166 : (B = A) ∨ (B = R) ∨ (A = R) ∨ (BE A B R) ∨ (BE B A R) ∨ (BE B R A) := (show CO B A R by bk)
      have h461 : AO A B C D E F := by
        rcases h166 with h168 | h173 | h221 | h251 | h327 | h399
        · have h171 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h169
              exact (show NE B A by bk) h168
            exact Classical.byContradiction hf
          exact h171
        · have h190 : NC C P G := by
            have hf : (CO C P G) → False := by
              intro h176
              have h177 : CO C R P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C R P by bk)))))
              have h178 : CO C B P := by subst h173; exact h177
              have h179 : CO G A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G A P by bk)))))
              have h183 : CO P C A := «lemma:collinear4» G P C A (by bk) (by bk) (by bk)
              have h187 : CO C A B := «lemma:collinear4» P C A B h183 (by bk) (by bk)
              exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
            exact nc_of_not_co hf
          obtain ⟨Q, h191⟩ := «postulate:Pasch-inner» C R P G A (by bk) (by bk) h190
          have h194 : BE G Q B := by have hr := (show BE G Q R by bk); subst h173; exact hr
          have h198 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr ((show BE B Q G by bk)))) (by bk)
          have h199 : RA B G Q := «lemma:ray5» B Q G h198
          have h203 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
          have h204 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h11
          have h205 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
          have h206 : RA B Q Q := «lemma:ray4» B Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
          have h211 : EA A B G A B Q := ⟨A, Q, A, Q, h203, h199, h203, h206, (show EE B A B A by bk), (show EE B Q B Q by bk), (show EE A Q A Q by bk), (show NC A B G by bk)⟩
          have h213 : AO A B G A B C := ⟨A, Q, C, (show BE A Q C by bk), h203, h204, h211⟩
          have h216 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h213 (by bk)
          have h219 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h217
              exact (show ¬(AO D E F A B C) by bk) h216
            exact Classical.byContradiction hf
          exact h219
        · have h249 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h222
              have h224 : BE P A C := by have hr := (show BE P R C by bk); subst h221; exact hr
              have h226 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) h22
              have h228 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
              have h230 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h11
              have h237 : ¬(BE A G C) := by
                intro h232
                have h234 : AO A B G A B C := ⟨A, G, C, h232, h228, h230, (show EA A B G A B G by bk)⟩
                have h235 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h234 (by bk)
                exact (show ¬(AO D E F A B C) by bk) h235
              have h242 : ¬(BE A C G) := by
                intro h238
                have h240 : AO A B C A B G := ⟨A, C, G, h238, h228, h226, (show EA A B C A B C by bk)⟩
                have h241 : AO A B C D E F := «lemma:angleorderrespectscongruence» A B C A B G D E F h240 (by bk)
                exact h222 h241
              have h243 : C = G := «lemma:outerconnectivity» P A C G h224 (by bk) h242 h237
              have h245 : EA A B G A B C := by have hr := (show EA A B C A B C by bk); subst h243; exact hr
              have h247 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F (by bk) h37
              exact h3 (show EA A B C D E F by bk)
            exact Classical.byContradiction hf
          exact h249
        · have h272 : NC C P A := by
            have hf : (CO C P A) → False := by
              intro h255
              have h256 : CO C R P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C R P by bk)))))
              have h259 : CO P A R := «lemma:collinear4» C P A R h255 (by bk) (by bk)
              have h260 : CO R B A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE R B A by bk)))))
              have h264 : CO A B P := «lemma:collinear4» R A B P (by bk) (by bk) (by bk)
              have h266 : CO G A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G A P by bk)))))
              have h270 : CO A B G := «lemma:collinear4» P A B G (by bk) (by bk) (by bk)
              exact nc_co_false (show NC A B G by bk) h270
            exact nc_of_not_co hf
          obtain ⟨M, h273⟩ := «postulate:Pasch-outer» A B R C P (by bk) (by bk) h272
          have h279 : BE M A G := «lemma:3.6a» P M A G (by bk) (by bk)
          have h297 : NC C M G := by
            have hf : (CO C M G) → False := by
              intro h281
              have h284 : BE P M G := «lemma:3.6b» P M A G (by bk) (by bk)
              have h285 : CO P M G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h284))))
              have h289 : CO G P C := «lemma:collinear4» M G P C (by bk) (by bk) (by bk)
              have h290 : CO P A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A G by bk)))))
              have h294 : CO P C A := «lemma:collinear4» G P C A h289 (by bk) (by bk)
              exact nc_co_false (show NC C P A by bk) (show CO C P A by bk)
            exact nc_of_not_co hf
          obtain ⟨Q, h298⟩ := «postulate:Pasch-inner» C B M G A (by bk) (by bk) h297
          have h304 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr ((show BE B Q G by bk)))) (by bk)
          have h305 : RA B G Q := «lemma:ray5» B Q G h304
          have h309 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
          have h310 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h11
          have h311 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
          have h312 : RA B Q Q := «lemma:ray4» B Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
          have h317 : EA A B G A B Q := ⟨A, Q, A, Q, h309, h305, h309, h312, (show EE B A B A by bk), (show EE B Q B Q by bk), (show EE A Q A Q by bk), (show NC A B G by bk)⟩
          have h319 : AO A B G A B C := ⟨A, Q, C, (show BE A Q C by bk), h309, h310, h317⟩
          have h322 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h319 (by bk)
          have h325 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h323
              exact (show ¬(AO D E F A B C) by bk) h322
            exact Classical.byContradiction hf
          exact h325
        · have h341 : NC P C B := by
            have hf : (CO P C B) → False := by
              intro h328
              have h329 : CO B A R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h327))))
              have h330 : CO P R C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P R C by bk)))))
              have h333 : CO C B R := «lemma:collinear4» P C B R h328 (by bk) (by bk)
              have h338 : CO B C A := «lemma:collinear4» R B C A (by bk) (by bk) (by bk)
              exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
            exact nc_of_not_co hf
          obtain ⟨Q, h342⟩ := «postulate:Pasch-outer» B A R P C h327 (by bk) h341
          have h344 : CO B C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE B Q C by bk))))))
          have h359 : NE G Q := by
            intro h345
            have h346 : BE B G C := by have hr := (show BE B Q C by bk); subst h345; exact hr
            have h347 : RA B C G := «lemma:ray4» B G C (Or.inl h346) h11
            have h348 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
            have h349 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) h22
            have h354 : EA A B G A B C := ⟨A, G, A, G, h348, h349, h348, h347, (show EE B A B A by bk), (show EE B G B G by bk), (show EE A G A G by bk), (show NC A B G by bk)⟩
            have h357 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F (by bk) (by bk)
            exact (show ¬(EA A B C D E F) by bk) h357
          have h377 : NC B C G := by
            have hf : (CO B C G) → False := by
              intro h360
              have h363 : RA A G Q := ⟨P, (show BE P A Q by bk), (show BE P A G by bk)⟩
              have h364 : CO A G Q := «lemma:rayimpliescollinear» A G Q h363
              have h370 : CO C B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
              have h371 : CO G Q B := «lemma:collinear5» C B G Q B (by bk) (by bk) (by bk) h370
              have h375 : CO G B A := «lemma:collinear4» Q G B A (by bk) (by bk) (by bk)
              exact nc_co_false h34 (show CO A B G by bk)
            exact nc_of_not_co hf
          have h381 : ¬(BE A Q G) := by
            intro h378
            have h380 : OS G B C A := ⟨Q, (show BE G Q A by bk), h344, h377⟩
            exact h164 h380
          have h382 : RA B C Q := «lemma:ray4» B Q C (Or.inl (show BE B Q C by bk)) h11
          have h383 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
          have h389 : ¬(BE A G Q) := by
            intro h384
            have h386 : AO A B G A B C := ⟨A, G, Q, h384, h383, h382, (show EA A B G A B G by bk)⟩
            have h388 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h386 (by bk)
            exact h4 h388
          have h394 : G = Q := «lemma:outerconnectivity» P A G Q (by bk) (by bk) (by bk) (by bk)
          have h397 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h395
              exact (show NE G Q by bk) h394
            exact Classical.byContradiction hf
          exact h397
        · have h459 : AO A B C D E F := by
            have hf : (¬(AO A B C D E F)) → False := by
              intro h400
              have h410 : NC P G B := by
                have hf : (CO P G B) → False := by
                  intro h403
                  have h404 : CO P A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A G by bk)))))
                  have h407 : CO G B A := «lemma:collinear4» P G B A h403 (by bk) (by bk)
                  exact nc_co_false (show NC A B G by bk) (show CO A B G by bk)
                exact nc_of_not_co hf
              obtain ⟨Q, h411⟩ := «postulate:Pasch-outer» B R A P G (by bk) (by bk) h410
              have h414 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr ((show BE B Q G by bk)))) (by bk)
              have h423 : ¬(BE R C Q) := by
                intro h415
                have h416 : RA B A R := «lemma:ray4» B R A (Or.inl (show BE B R A by bk)) h8
                have h417 : RA B G Q := «lemma:ray4» B Q G (Or.inl (show BE B Q G by bk)) h22
                have h419 : AO A B C A B G := ⟨R, C, Q, h415, h416, h417, (show EA A B C A B C by bk)⟩
                have h422 : AO A B C D E F := «lemma:angleorderrespectscongruence» A B C A B G D E F h419 (by bk)
                exact h400 h422
              have h442 : ¬(BE R Q C) := by
                intro h424
                have h426 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
                have h427 : RA B Q G := «lemma:ray4» B G Q (Or.inr (Or.inr ((show BE B Q G by bk)))) (by bk)
                have h429 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) h22
                have h434 : EA A B G A B Q := ⟨A, G, A, G, h426, h429, h426, h427, (show EE B A B A by bk), (show EE B G B G by bk), (show EE A G A G by bk), (show NC A B G by bk)⟩
                have h435 : RA B A R := «lemma:ray4» B R A (Or.inl (show BE B R A by bk)) h8
                have h437 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h11
                have h438 : AO A B G A B C := ⟨R, Q, C, h424, h435, h437, h434⟩
                have h440 : AO D E F A B C := «lemma:angleorderrespectscongruence2» A B G A B C D E F h438 (by bk)
                exact (show ¬(AO D E F A B C) by bk) h440
              have h445 : Q = C := «lemma:outerconnectivity» P R Q C (by bk) (by bk) h442 h423
              have h447 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h11
              have h448 : RA B C G := by subst h445; exact h414
              have h450 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h8
              have h452 : RA B G G := «lemma:ray4» B G G (Or.inr (Or.inl (show G = G by bk))) h22
              have h456 : EA A B C A B G := ⟨A, G, A, G, h450, h448, h450, h452, (show EE B A B A by bk), (show EE B G B G by bk), (show EE A G A G by bk), h1⟩
              have h457 : EA A B C D E F := «lemma:equalanglestransitive» A B C A B G D E F h456 h37
              exact h3 (show EA A B C D E F by bk)
            exact Classical.byContradiction hf
          exact h459
      exact h461
  exact h463

end Euclid
