import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray1
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_supplements
import EuclidAuto.Prop16
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:27» (A E B C F D : 𝕄) (h1 : BE A E B) (h2 : BE C F D) (h3 : EA A E F E F D) (h4 : OS A E F D) :
    PR A B C D := by
  obtain ⟨H, h7⟩ := id h4
  have h11 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h13 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h16'⟩ := (show EA E F D A E F by bk)
  have h16 : NC E F D := h16'.2.2.2.2.2.2.2
  have h17 : NE E F := («lemma:angledistinct» E F D A E F (by bk)).1
  have h324 : ¬(ME A B C D) := by
    intro h19
    obtain ⟨G, h20⟩ := id h19
    have h26 : CO A G E := «lemma:collinear4» B A G E (by bk) (by bk) (by bk)
    have h29 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h17
    have h30 : SU A E F F B := ⟨h29, h1⟩
    have h32 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
    have h34 : SU D F E E C := ⟨h32, (show BE D F C by bk)⟩
    have h36 : EA A E F D F E := «lemma:equalanglestransitive» A E F E F D D F E h3 (by bk)
    have h37 : EA F E B E F C := «lemma:supplements» A E F D F E F B E C h36 h30 h34
    have h38 : EA B E F C F E := «lemma:equalanglesflip» F E B E F C h37
    have h125 : ¬(BE A E G) := by
      intro h39
      have h42 : CO E F E := Or.inr (Or.inl (show E = E by bk))
      have h46 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h49 : CO D G F := «lemma:collinear4» C D G F (by bk) (by bk) (by bk)
      have h54 : NE F G := by
        intro h51
        have h52 : CO A E F := by have hr := (show CO A E G by bk); subst h51; exact hr
        exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
      have h61 : NC E F G := by
        have hf : (CO E F G) → False := by
          intro h56
          have h58 : CO F E D := «lemma:collinear4» G F E D (by bk) (by bk) (by bk)
          exact nc_co_false (show NC E F D by bk) (show CO E F D by bk)
        exact nc_of_not_co hf
      have h64 : SS D G E F := ⟨A, H, E, (show CO E F H by bk), h42, (show BE D H A by bk), (show BE G E A by bk), (show NC E F D by bk), h61⟩
      have h67 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
      have h70 : OS D E F C := ⟨F, (show BE D F C by bk), h67, (show NC E F D by bk)⟩
      have h71 : OS G E F C := «lemma:planeseparation» G D E F C (by bk) h70
      obtain ⟨R, h72⟩ := id h71
      have h101 : F = R := by
        have hf : (NE F R) → False := by
          intro h74
          have h75 : CO G R C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G R C by bk)))))
          have h89 : CO D F G := «lemma:collinear4» C D F G (by bk) (by bk) (by bk)
          have h93 : CO F G C := «lemma:collinear4» D F G C h89 (by bk) (by bk)
          have h96 : CO R F D := «lemma:collinear5» C G R F D (by bk) (by bk) (by bk) (by bk)
          have h98 : CO F D E := «lemma:collinear4» R F D E h96 (by bk) (by bk)
          exact nc_co_false (show NC E F D by bk) (show CO E F D by bk)
        exact Classical.byContradiction hf
      have h102 : BE G F C := by have hr := (show BE G R C by bk); subst h101; exact hr
      have h106 : NC E G F := by
        have hf : (CO E G F) → False := by
          intro h103
          exact nc_co_false (show NC E F G by bk) (show CO E F G by bk)
        exact nc_of_not_co hf
      have h107 : TR E G F := h106
      have h108 : AO G E F E F C := («proposition:16» E G F C h107 h102).1
      have h110 : AO G E F F E B := «lemma:angleorderrespectscongruence» G E F E F C F E B h108 (by bk)
      have h112 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h17
      have h113 : RA E G B := ⟨A, h1, h39⟩
      have h116 : NC G E F := by
        have hf : (CO G E F) → False := by
          intro h114
          exact nc_co_false h106 (show CO E G F by bk)
        exact nc_of_not_co hf
      have h118 : EA G E F B E F := «lemma:equalangleshelper» G E F G E F B F (by bk) h113 h112
      obtain ⟨v5_U, v6_V, v7_u, v8_v, h119'⟩ := id h38
      have h119 : NC B E F := h119'.2.2.2.2.2.2.2
      have h121 : EA G E F F E B := «lemma:equalanglestransitive» G E F B E F F E B h118 (by bk)
      have h123 : AO F E B F E B := «lemma:angleorderrespectscongruence2» G E F F E B F E B h110 (by bk)
      have h124 : ¬(AO F E B F E B) := «lemma:angletrichotomy» F E B F E B h123
      exact h124 h123
    have h205 : ¬(RA E A G) := by
      intro h126
      have h128 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h17
      have h129 : RA E G A := «lemma:ray5» E A G h126
      have h131 : EA E F D G E F := «lemma:equalangleshelper» E F D A E F G F (by bk) h126 h128
      have h133 : (BE E A G) ∨ (G = A) ∨ (BE E G A) := «lemma:ray1» E G A h129
      have h145 : BE B E G := by
        rcases h133 with h135 | h139 | h142
        · have h137 : BE B E G := «lemma:3.7b» B E A G (by bk) h135
          exact h137
        · have h140 : BE B E G := by have hr := (show BE B E A by bk); subst h139; exact hr
          exact h140
        · have h143 : BE B E G := «axiom:innertransitivity» B E A G (by bk) h142
          exact h143
      have h148 : CO E F E := Or.inr (Or.inl (show E = E by bk))
      have h162 : NC E F G := by
        have hf : (CO E F G) → False := by
          intro h149
          have h152 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          have h154 : CO A G E := «lemma:collinear4» B A G E (by bk) (by bk) (by bk)
          have h159 : CO E A F := «lemma:collinear4» G E A F (by bk) (by bk) (by bk)
          exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
        exact nc_of_not_co hf
      have h164 : SS A G E F := ⟨B, E, E, h148, h148, h1, (show BE G E B by bk), (show NC E F A by bk), h162⟩
      have h167 : OS G E F D := «lemma:planeseparation» G A E F D (by bk) (by bk)
      obtain ⟨P, h168⟩ := id h167
      have h170 : CO G P D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G P D by bk)))))
      have h187 : P = F := by
        have hf : (NE P F) → False := by
          intro h172
          have h176 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          have h178 : CO D G F := «lemma:collinear4» C D G F (by bk) (by bk) (by bk)
          have h180 : CO D P F := «lemma:collinear4» G D P F (by bk) (by bk) (by bk)
          have h183 : CO F D E := «lemma:collinear4» P F D E (by bk) (by bk) h172
          have h186 : NC F D E := by
            have hf : (CO F D E) → False := by
              intro h184
              exact nc_co_false h16 (show CO E F D by bk)
            exact nc_of_not_co hf
          exact nc_co_false h186 h183
        exact Classical.byContradiction hf
      have h188 : BE G F D := by have hr := (show BE G P D by bk); subst h187; exact hr
      have h192 : NC F E A := by
        have hf : (CO F E A) → False := by
          intro h190
          exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
        exact nc_of_not_co hf
      have h194 : EA F E A F E G := «lemma:equalangleshelper» F E A F E A F G (by bk) h128 (by bk)
      obtain ⟨v9_U, v10_V, v11_u, v12_v, h196'⟩ := (show EA F E G F E A by bk)
      have h196 : NC F E G := h196'.2.2.2.2.2.2.2
      have h200 : NC E G F := by
        have hf : (CO E G F) → False := by
          intro h198
          exact nc_co_false h196 (show CO F E G by bk)
        exact nc_of_not_co hf
      have h201 : TR E G F := h200
      have h202 : AO G E F E F D := («proposition:16» E G F D h201 (by bk)).1
      have h203 : AO E F D E F D := «lemma:angleorderrespectscongruence2» G E F E F D E F D h202 h131
      have h204 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h203
      exact h204 h203
    have h206 : (A = E) ∨ (A = G) ∨ (E = G) ∨ (BE E A G) ∨ (BE A E G) ∨ (BE A G E) := (show CO A E G by bk)
    have h323 : ¬(ME A B C D) := by
      rcases h206 with h208 | h213 | h244 | h303 | h310 | h315
      · have h211 : ¬(ME A B C D) := by
          intro h209
          exact (show NE A E by bk) h208
        exact h211
      · have h231 : H = F := by
          have hf : (NE H F) → False := by
            intro h214
            have h218 : CO D G F := «lemma:collinear4» C D G F (by bk) (by bk) (by bk)
            have h219 : CO D A F := by subst h213; exact h218
            have h220 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A H D by bk)))))
            have h224 : CO A F H := «lemma:collinear4» D A F H h219 (by bk) (by bk)
            have h228 : CO F A E := «lemma:collinear4» H F A E (by bk) (by bk) h214
            exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
          exact Classical.byContradiction hf
        have h232 : BE A F D := by have hr := (show BE A H D by bk); subst h231; exact hr
        have h235 : NC E A F := by
          have hf : (CO E A F) → False := by
            intro h233
            exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
          exact nc_of_not_co hf
        have h236 : TR E A F := h235
        have h237 : AO A E F E F D := («proposition:16» E A F D h236 h232).1
        have h239 : AO E F D E F D := «lemma:angleorderrespectscongruence2» A E F E F D E F D h237 (by bk)
        have h242 : ¬(ME A B C D) := by
          intro h240
          have h241 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h239
          exact h241 h239
        exact h242
      · have h245 : CO C D E := by have hr := (show CO C D G by bk); subst h244; exact hr
        have h247 : CO D E F := «lemma:collinear4» C D E F h245 (by bk) (by bk)
        have h297 : E = F := by
          have hf : (NE E F) → False := by
            intro h250
            have h251 : CO F D H := «lemma:collinear4» E F D H (by bk) (by bk) h250
            have h253 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A H D by bk)))))
            have h257 : CO H F A := «lemma:collinear4» D H F A (by bk) (by bk) (by bk)
            have h264 : H = F := by
              have hf : (NE H F) → False := by
                intro h260
                have h261 : CO F A E := «lemma:collinear4» H F A E h257 (by bk) h260
                exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
              exact Classical.byContradiction hf
            have h265 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A H D by bk)))))
            have h266 : CO A F D := by subst h264; exact h253
            have h271 : NE D F := by have hr := (show NE D H by bk); subst h264; exact hr
            have h272 : CO F A C := «lemma:collinear4» D F A C (by bk) (by bk) h271
            have h279 : CO C G F := «lemma:collinear4» D C G F (by bk) (by bk) (by bk)
            have h285 : C = F := by
              have hf : (NE C F) → False := by
                intro h281
                have h282 : CO F A G := «lemma:collinear4» C F A G (by bk) (by bk) h281
                have h283 : CO F A E := by subst h244; exact h282
                exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
              exact Classical.byContradiction hf
            have h286 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A H D by bk)))))
            have h287 : CO A C D := by subst h285; exact h266
            have h289 : CO F D A := by have hr := (show CO C D A by bk); subst h285; exact hr
            have h290 : CO C D E := h245
            have h291 : CO F D E := by subst h285; exact h245
            have h294 : NE D F := h271
            have h295 : CO F E A := «lemma:collinear4» D F E A (by bk) (by bk) h294
            exact nc_co_false (show NC E F A by bk) (show CO E F A by bk)
          exact Classical.byContradiction hf
        have h298 : CO E F A := Or.inl h297
        have h301 : ¬(ME A B C D) := by
          intro h299
          exact nc_co_false (show NC E F A by bk) h298
        exact h301
      · have h305 : RA E A G := «lemma:ray4» E G A (Or.inr (Or.inr (h303))) (by bk)
        have h308 : ¬(ME A B C D) := by
          intro h306
          exact (show ¬(RA E A G) by bk) h305
        exact h308
      · have h313 : ¬(ME A B C D) := by
          intro h311
          exact (show ¬(BE A E G) by bk) h310
        exact h313
      · have h318 : RA E A G := «lemma:ray4» E G A (Or.inl (show BE E G A by bk)) (by bk)
        have h321 : ¬(ME A B C D) := by
          intro h319
          exact (show ¬(RA E A G) by bk) h318
        exact h321
    exact h323 h19
  have h327 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h328 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h330 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h331 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h335 : BE E H F := «lemma:collinearbetween» A E B C F D H h11 h13 (by bk) (by bk) (by bk) (by bk) h324 (by bk) (by bk)
  have h338 : PR A B C D := ⟨A, E, F, D, H, (show NE A B by bk), (show NE C D by bk), h327, h328, (show NE A E by bk), h331, h330, (show NE F D by bk), h324, (show BE A H D by bk), (show BE F H E by bk)⟩
  exact h338

end Euclid
