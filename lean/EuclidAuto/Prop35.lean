import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7b
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_parallelPasch
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop34
import EuclidAuto.Prop35A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:35» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : CO A D E) (h4 : CO A D F) :
    EF A B C D E B C F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : (PR E B C F) ∧ (PR E F B C) := h2
  have h14 : EE A D B C := («proposition:34» A B C D h1).1
  have h15 : EE E F B C := («proposition:34» E B C F h2).1
  have h17 : EE A D E F := «lemma:congruencetransitive» A D B C E F h14 (by bk)
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h18'⟩ := (show PR A D B C by bk)
  have h18 : NE A D := h18'.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h19'⟩ := (show PR E F B C by bk)
  have h19 : NE E F := h19'.1
  have h382 : EF A B C D E B C F := by
    have hf : (¬(EF A B C D E B C F)) → False := by
      intro h21
      have h30 : ¬(BE A D F) := by
        intro h22
        have h23 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
        have h27 : CO A F E := «lemma:collinear4» D A F E (by bk) (by bk) (by bk)
        have h29 : EF A B C D E B C F := «proposition:35A» A B C D E F h1 h2 h22 (by bk)
        exact h21 h29
      have h77 : ¬(BE A D E) := by
        intro h31
        obtain ⟨H, h32⟩ := «lemma:parallelPasch» A B C D E h1 h31
        have h36 : CO B H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B H E by bk)))))
        have h38 : NC A D B := («lemma:parallelNC» A D B C (by bk)).1
        have h39 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
        have h41 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
        have h43 : NC D E B := «lemma:NChelper» A D B D E h38 h41 h39 (by bk)
        have h46 : OS D B E C := ⟨H, (show BE D H C by bk), (show CO B E H by bk), (show NC B E D by bk)⟩
        have h47 : OS C B E D := «lemma:oppositesidesymmetric» D B E C h46
        have h50 : TP B E F C := «lemma:paralleldef2B» B E F C (by bk)
        have h51 : SS F C B E := h50.2.2.2
        have h52 : OS F B E D := «lemma:planeseparation» F C B E D h51 h47
        obtain ⟨e, h53⟩ := id h52
        have h56 : CO F e D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F e D by bk)))))
        have h71 : e = E := by
          have hf : (NE e E) → False := by
            intro h57
            have h62 : CO D E F := «lemma:collinear4» A D E F (by bk) (by bk) (by bk)
            have h65 : CO D E e := «lemma:collinear4» F D E e (by bk) (by bk) (by bk)
            have h68 : CO E D B := «lemma:collinear4» e E D B (by bk) (by bk) h57
            exact nc_co_false (show NC B E D by bk) (show CO B E D by bk)
          exact Classical.byContradiction hf
        have h72 : BE F E D := by have hr := (show BE F e D by bk); subst h71; exact hr
        have h75 : BE A D F := «lemma:3.7b» A D E F (by bk) (by bk)
        exact (show ¬(BE A D F) by bk) h75
      have h81 : PG D C B A := ⟨(show PR D C B A by bk), (show PR D A C B by bk)⟩
      have h85 : PG F C B E := ⟨(show PR F C B E by bk), (show PR F E C B by bk)⟩
      have h98 : ¬(BE E A D) := by
        intro h86
        have h88 : CO D A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D A E by bk)))))
        have h91 : CO D E F := «lemma:collinear4» A D E F (by bk) h4 (by bk)
        have h93 : EF D C B A F C B E := «proposition:35A» D C B A F E h81 h85 (by bk) (by bk)
        have h94 : EF D C B A E B C F := («axiom:EFpermutation» D C B A F C B E h93).2.1
        have h95 : EF E B C F D C B A := «axiom:EFsymmetric» D C B A E B C F h94
        have h96 : EF E B C F A B C D := («axiom:EFpermutation» E B C F D C B A h95).2.1
        have h97 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h96
        exact h21 h97
      have h146 : ¬(BE D A F) := by
        intro h99
        obtain ⟨H, h100⟩ := «lemma:parallelPasch» D C B A F h81 h99
        have h104 : CO C H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C H F by bk)))))
        have h106 : NC D A C := («lemma:parallelNC» D A C B (by bk)).1
        have h107 : CO D A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h99))))
        have h109 : CO D A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
        have h111 : NC A F C := «lemma:NChelper» D A C A F h106 h109 h107 (by bk)
        have h114 : OS A C F B := ⟨H, (show BE A H B by bk), (show CO C F H by bk), (show NC C F A by bk)⟩
        have h115 : OS B C F A := «lemma:oppositesidesymmetric» A C F B h114
        have h118 : TP C F E B := «lemma:paralleldef2B» C F E B (by bk)
        have h119 : SS E B C F := h118.2.2.2
        have h120 : OS E C F A := «lemma:planeseparation» E B C F A h119 h115
        obtain ⟨e, h121⟩ := id h120
        have h139 : e = F := by
          have hf : (NE e F) → False := by
            intro h124
            have h129 : CO A F E := «lemma:collinear4» D A F E (by bk) (by bk) (by bk)
            have h131 : CO E e A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E e A by bk)))))
            have h133 : CO A F e := «lemma:collinear4» E A F e (by bk) (by bk) (by bk)
            have h136 : CO F A C := «lemma:collinear4» e F A C (by bk) (by bk) h124
            exact nc_co_false (show NC C F A by bk) (show CO C F A by bk)
          exact Classical.byContradiction hf
        have h140 : BE E F A := by have hr := (show BE E e A by bk); subst h139; exact hr
        have h143 : BE D A E := «lemma:3.7b» D A F E (by bk) (by bk)
        exact (show ¬(BE E A D) by bk) (show BE E A D by bk)
      have h148 : (A = D) ∨ (A = F) ∨ (D = F) ∨ (BE D A F) ∨ (BE A D F) ∨ (BE A F D) := (show CO A D F by bk)
      have h150 : (A = D) ∨ (A = E) ∨ (D = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := (show CO A D E by bk)
      have h212 : NE A F := by
        intro h151
        have h152 : (F = D) ∨ (F = E) ∨ (D = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := by subst h151; exact h150
        have h211 : NE A F := by
          rcases h152 with h154 | h160 | h166 | h187 | h193 | h198
          · have h155 : A = D := by subst h151; exact h154
            have h158 : NE A F := by
              intro h156
              exact (show NE A D by bk) h155
            exact h158
          · have h164 : NE A F := by
              intro h161
              exact (show NE F E by bk) h160
            exact h164
          · have h185 : NE A F := by
              intro h167
              obtain ⟨p, h168⟩ := «lemma:diagonalsmeet» E B C F h2
              have h171 : CO E p C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E p C by bk)))))
              have h172 : CO B p F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B p F by bk)))))
              have h175 : NC E F C := («lemma:parallelNC» E B F C (by bk)).2.1
              have h177 : NC E F B := («lemma:parallelNC» E F B C (by bk)).1
              have h180 : ME E C F B := ⟨p, (show NE E C by bk), (show NE F B by bk), (show CO E C p by bk), (show CO F B p by bk)⟩
              have h181 : ME D C F B := by subst h166; exact h180
              have h182 : ME D C A B := by subst h151; exact h181
              obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h184'⟩ := (show PR D C A B by bk)
              have h184 : ¬(ME D C A B) := h184'.2.2.2.2.2.2.2.2.1
              exact h184 h182
            exact h185
          · have h191 : NE A F := by
              intro h188
              exact (show ¬(BE E A D) by bk) (show BE E A D by bk)
            exact h191
          · have h196 : NE A F := by
              intro h194
              exact (show ¬(BE A D E) by bk) h193
            exact h196
          · have h209 : NE A F := by
              intro h199
              have h201 : EE F E A E := by have hr := (show EE A E A E by bk); subst h151; exact hr
              have h203 : LT F E A D := ⟨E, h198, (show EE A E F E by bk)⟩
              have h205 : LT F E E F := «lemma:lessthancongruence» F E A D E F h203 (by bk)
              have h206 : EE E F F E := «cn:equalityreverse» E F
              have h207 : LT F E F E := «lemma:lessthancongruence» F E E F F E h205 h206
              have h208 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h207
              exact h208 h207
            exact h209
        exact h211 h151
      have h273 : NE D F := by
        intro h213
        have h214 : (A = F) ∨ (A = E) ∨ (F = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := by subst h213; exact h150
        have h272 : NE D F := by
          rcases h214 with h216 | h221 | h239 | h245 | h251 | h256
          · have h219 : NE D F := by
              intro h217
              exact (show NE A F by bk) h216
            exact h219
          · have h237 : NE D F := by
              intro h222
              obtain ⟨M, h223⟩ := «lemma:diagonalsmeet» A B C D h1
              have h233 : NC A B C := by
                have hf : (CO A B C) → False := by
                  intro h226
                  have h228 : CO C D C := Or.inr (Or.inl (show C = C by bk))
                  obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h229'⟩ := (show PR A B D C by bk)
                  have h229 : NE A B := h229'.1
                  obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h230'⟩ := (show PR A B C D by bk)
                  have h230 : NE C D := h230'.2.1
                  have h231 : ME A B C D := ⟨C, h229, h230, h226, h228⟩
                  obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h232'⟩ := (show PR A B C D by bk)
                  have h232 : ¬(ME A B C D) := h232'.2.2.2.2.2.2.2.2.1
                  exact h232 h231
                exact nc_of_not_co hf
              have h234 : EF A B C D A B C D := «lemma:EFreflexive» A M C B D (by bk) (by bk) h233
              have h235 : EF A B C D E B C D := by subst h221; exact h234
              have h236 : EF A B C D E B C F := by subst h213; exact h235
              exact h21 h236
            exact h237
          · have h243 : NE D F := by
              intro h240
              have h241 : F = E := h239
              exact h19 (show E = F by bk)
            exact h243
          · have h249 : NE D F := by
              intro h246
              exact (show ¬(BE E A D) by bk) (show BE E A D by bk)
            exact h249
          · have h254 : NE D F := by
              intro h252
              exact (show ¬(BE A D E) by bk) h251
            exact h254
          · have h270 : NE D F := by
              intro h257
              have h260 : LT D E D A := ⟨E, (show BE D E A by bk), (show EE D E D E by bk)⟩
              have h261 : EE D E F E := by have hr := (show EE D E D E by bk); subst h213; exact hr
              have h262 : LT F E D A := «lemma:lessthancongruence2» D E D A F E h260 h261
              have h263 : EE F E E F := «cn:equalityreverse» F E
              have h264 : LT E F D A := «lemma:lessthancongruence2» F E D A E F h262 h263
              have h265 : EE D A A D := «cn:equalityreverse» D A
              have h266 : LT E F A D := «lemma:lessthancongruence» E F D A A D h264 h265
              have h268 : LT E F E F := «lemma:lessthancongruence» E F A D E F h266 (by bk)
              have h269 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h268
              exact h269 h268
            exact h270
        exact h272 h213
      have h303 : BE A F D := by
        rcases h148 with h275 | h280 | h285 | h290 | h295 | h300
        · have h278 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h276
              exact (show NE A D by bk) h275
            exact Classical.byContradiction hf
          exact h278
        · have h283 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h281
              exact (show NE A F by bk) h280
            exact Classical.byContradiction hf
          exact h283
        · have h288 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h286
              exact (show NE D F by bk) h285
            exact Classical.byContradiction hf
          exact h288
        · have h293 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h291
              exact (show ¬(BE D A F) by bk) h290
            exact Classical.byContradiction hf
          exact h293
        · have h298 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h296
              exact (show ¬(BE A D F) by bk) h295
            exact Classical.byContradiction hf
          exact h298
        · exact (show BE A F D by bk)
      have h346 : BE A E D := by
        rcases h150 with h305 | h310 | h321 | h332 | h338 | h343
        · have h308 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h306
              exact (show NE A D by bk) h305
            exact Classical.byContradiction hf
          exact h308
        · have h319 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h311
              have h314 : EE A F E F := by have hr := (show EE A F A F by bk); subst h310; exact hr
              have h315 : LT E F A D := ⟨F, (show BE A F D by bk), h314⟩
              have h317 : LT E F E F := «lemma:lessthancongruence» E F A D E F h315 (by bk)
              have h318 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h317
              exact h318 h317
            exact Classical.byContradiction hf
          exact h319
        · have h330 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h322
              have h325 : LT D F D A := ⟨F, (show BE D F A by bk), (show EE D F D F by bk)⟩
              have h326 : LT E F D A := by subst h321; exact h325
              have h328 : LT E F E F := «lemma:lessthancongruence» E F D A E F h326 (by bk)
              have h329 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h328
              exact h329 h328
            exact Classical.byContradiction hf
          exact h330
        · have h336 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h333
              exact (show ¬(BE E A D) by bk) (show BE E A D by bk)
            exact Classical.byContradiction hf
          exact h336
        · have h341 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h339
              exact (show ¬(BE A D E) by bk) h338
            exact Classical.byContradiction hf
          exact h341
        · exact (show BE A E D by bk)
      have h362 : ¬(BE A E F) := by
        intro h347
        have h348 : BE E F D := «lemma:3.6a» A E F D h347 h303
        have h350 : LT E F E D := ⟨F, h348, (show EE E F E F by bk)⟩
        have h354 : LT D E D A := ⟨E, (show BE D E A by bk), (show EE D E D E by bk)⟩
        have h355 : EE E D D E := «cn:equalityreverse» E D
        have h356 : LT E F D E := «lemma:lessthancongruence» E F E D D E h350 h355
        have h357 : LT E F D A := «lemma:lessthantransitive» E F D E D A h356 h354
        have h358 : EE D A A D := «cn:equalityreverse» D A
        have h359 : LT E F A D := «lemma:lessthancongruence» E F D A A D h357 h358
        have h360 : LT E F E F := «lemma:lessthancongruence» E F A D E F h359 h17
        have h361 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h360
        exact h361 h360
      have h379 : ¬(BE A F E) := by
        intro h363
        have h364 : BE F E D := «lemma:3.6a» A F E D h363 h346
        have h366 : LT F E F D := ⟨E, h364, (show EE F E F E by bk)⟩
        have h370 : LT D F D A := ⟨F, (show BE D F A by bk), (show EE D F D F by bk)⟩
        have h371 : EE F D D F := «cn:equalityreverse» F D
        have h372 : LT F E D F := «lemma:lessthancongruence» F E F D D F h366 h371
        have h373 : LT F E D A := «lemma:lessthantransitive» F E D F D A h372 h370
        have h374 : EE D A A D := «cn:equalityreverse» D A
        have h375 : LT F E A D := «lemma:lessthancongruence» F E D A A D h373 h374
        have h377 : LT F E F E := «lemma:lessthancongruence» F E A D F E h375 (by bk)
        have h378 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h377
        exact h378 h377
      have h380 : E = F := «axiom:connectivity» A E D F h346 h303 h362 h379
      exact (show NE E F by bk) h380
    exact Classical.byContradiction hf
  exact h382

end Euclid
