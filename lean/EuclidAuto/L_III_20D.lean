import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_III_02converse
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear5
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_insidecircle
import EuclidAuto.L_insidecrossbar
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_trichotomy2
import EuclidAuto.L_twosides
import EuclidAuto.Prop05
import EuclidAuto.Prop10
import EuclidAuto.Prop32
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_20
import EuclidAuto.PropIII_20A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.20D» (J F P Q A B D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : SS F A B D) :
    DA B F D B A D := by
  obtain ⟨x, u, v, h6⟩ := id h5
  have h13 : SS F A D B := «lemma:samesideflip» F A B D h5
  have h20 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h21 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h4
  have h22 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h23 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h24 : NE F D := «lemma:centernotoncircle» J F P Q D h1 h4
  have h26 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h27 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h3
  have h28 : EE F D P Q := «axiom:circle-center-radius» J F P Q D h1 h4
  have h29 : NE P Q := «axiom:nocollapse» F D P Q h24 h28
  have h32 : IC F J := ⟨F, P, Q, h1, Or.inl (show F = F by bk)⟩
  have h416 : DA B F D B A D := by
    have hor : (CO A B F) ∨ (¬(CO A B F)) := Classical.byCases (fun h : CO A B F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h37 | h74
    · have h38 : BE A F B := «lemma:III.02converse» J F P Q A B F h1 h29 h2 h3 (by bk) h37 h32
      have h40 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h41 : NC A F D := «lemma:NChelper» A B D A F (by bk) h40 h37 (by bk)
      have h44 : TR D A F := (show NC D A F by bk)
      have h45 : AS F D A D A F D F B := «proposition:32» D A F B h44 h38
      have h46 : TR F A D := (show NC F A D by bk)
      have h47 : IS F A D := ⟨h46, h21⟩
      have h48 : EA F A D F D A := «proposition:05» F A D h47
      have h51 : EA F D A D A F := «lemma:equalanglestransitive» F D A F A D D A F (by bk) (by bk)
      have h52 : CO A F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
      have h53 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
      have h55 : NC F B D := «lemma:NChelper» A F D F B h41 h52 h53 (by bk)
      have h58 : AS F D A D A F B F D := «lemma:angleaddition2» F D A D A F D F B B F D h45 (by bk)
      have h59 : DA B F D F D A := «lemma:sumofequalsisdouble» F D A D A F B F D h51 h58
      obtain ⟨G, h60⟩ := id h59
      have h66 : RA A F B := «lemma:ray4» A B F (Or.inr (Or.inr (h38))) (by bk)
      have h68 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
      have h69 : EA F A D B A D := «lemma:equalangleshelper» F A D F A D B D (by bk) h66 h68
      have h70 : EA F D A B A D := «lemma:equalanglestransitive» F D A F A D B A D (by bk) h69
      have h71 : EA B F G B A D := «lemma:equalanglestransitive» B F G F D A B A D (by bk) h70
      have h72 : DA B F D B A D := ⟨G, (show EA B F G G F D by bk), (show BE B G D by bk), h71⟩
      exact h72
    · have h77 : NC A B F := by
        have hf : (CO A B F) → False := by
          intro h75
          exact (show ¬(CO A B F) by bk) h75
        exact nc_of_not_co hf
      have h414 : DA B F D B A D := by
        have hor : (CO A D F) ∨ (¬(CO A D F)) := Classical.byCases (fun h : CO A D F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h79 | h108
        · have h80 : BE A F D := «lemma:III.02converse» J F P Q A D F h1 h29 h2 h4 (by bk) h79 h32
          have h81 : CO A D A := Or.inr (Or.inl (show A = A by bk))
          have h82 : NC A F B := «lemma:NChelper» A D B A F (by bk) h81 h79 (by bk)
          have h85 : TR B A F := (show NC B A F by bk)
          have h86 : AS F B A B A F B F D := «proposition:32» B A F D h85 h80
          have h87 : TR F A B := (show NC F A B by bk)
          have h88 : IS F A B := ⟨h87, h20⟩
          have h89 : EA F A B F B A := «proposition:05» F A B h88
          have h92 : EA F B A B A F := «lemma:equalanglestransitive» F B A F A B B A F (by bk) (by bk)
          have h93 : DA B F D F B A := «lemma:sumofequalsisdouble» F B A B A F B F D h92 h86
          obtain ⟨G, h94⟩ := id h93
          have h100 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
          have h102 : RA A F D := «lemma:ray4» A D F (Or.inr (Or.inr (h80))) (by bk)
          have h103 : EA B A F B A D := «lemma:equalangleshelper» B A F B A F B D (by bk) h100 h102
          have h104 : EA F B A B A D := «lemma:equalanglestransitive» F B A B A F B A D h92 h103
          have h105 : EA B F G B A D := «lemma:equalanglestransitive» B F G F B A B A D (by bk) h104
          have h106 : DA B F D B A D := ⟨G, (show EA B F G G F D by bk), (show BE B G D by bk), h105⟩
          exact h106
        · have h111 : NC A D F := by
            have hf : (CO A D F) → False := by
              intro h109
              exact (show ¬(CO A D F) by bk) h109
            exact nc_of_not_co hf
          have h112 : (SS F D A B) ∨ (OS F A B D) := «lemma:twosides» A B F D (by bk) h24 h77 (by bk)
          have h113 : (SS F B A D) ∨ (OS F A D B) := «lemma:twosides» A D F B (by bk) h23 h111 (by bk)
          have h412 : DA B F D B A D := by
            rcases h112 with h115 | h281
            · have h279 : DA B F D B A D := by
                rcases h113 with h117 | h181
                · obtain ⟨H, h118⟩ := «lemma:insidecrossbar» F D A B h115 h117
                  have h121 : IC H J := «proposition:III.02» J F P Q B D H h1 h3 h4 (by bk)
                  have h122 : CO B H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B H D by bk)))))
                  have h124 : (A = F) ∨ (A = H) ∨ (F = H) ∨ (BE F A H) ∨ (BE A F H) ∨ (BE A H F) := (show CO A F H by bk)
                  have h176 : BE A F H := by
                    rcases h124 with h126 | h131 | h138 | h145 | h167 | h169
                    · have h129 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h127
                          exact (show NE A F by bk) h126
                        exact Classical.byContradiction hf
                      exact h129
                    · have h136 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h132
                          have h134 : CO B D A := by have hr := (show CO B D H by bk); subst h131; exact hr
                          exact nc_co_false (show NC B D A by bk) h134
                        exact Classical.byContradiction hf
                      exact h136
                    · have h143 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h139
                          have h141 : CO B D F := by have hr := (show CO B D H by bk); subst h138; exact hr
                          exact nc_co_false (show NC B D F by bk) h141
                        exact Classical.byContradiction hf
                      exact h143
                    · have h165 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h146
                          have h147 : (H = F) ∨ (LT F H P Q) := «lemma:insidecircle» J F P Q H h1 h29 h121
                          have h158 : LT F H P Q := by
                            rcases h147 with h151 | h156
                            · have h154 : LT F H P Q := by
                                have hf : (¬(LT F H P Q)) → False := by
                                  intro h152
                                  exact (show NE H F by bk) h151
                                exact Classical.byContradiction hf
                              exact h154
                            · exact h156
                          have h160 : LT F A F H := ⟨A, h145, (show EE F A F A by bk)⟩
                          have h161 : LT F A P Q := «lemma:lessthantransitive» F A F H P Q h160 h158
                          have h163 : LT F A F A := «lemma:lessthancongruence» F A P Q F A h161 (by bk)
                          have h164 : ¬(LT F A F A) := «lemma:trichotomy2» F A F A h163
                          exact h164 h163
                        exact Classical.byContradiction hf
                      exact h165
                    · exact h167
                    · have h174 : BE A F H := by
                        have hf : (¬(BE A F H)) → False := by
                          intro h170
                          have h171 : OS A B D F := ⟨H, h169, (show CO B D H by bk), (show NC B D A by bk)⟩
                          have h172 : OS F B D A := «lemma:oppositesidesymmetric» A B D F h171
                          have h173 : ¬(OS F B D A) := «lemma:samenotopposite» F A B D h5
                          exact h173 h172
                        exact Classical.byContradiction hf
                      exact h174
                  have h179 : DA B F D B A D := «proposition:III.20A» A F D B H (by bk) h21 h20 (by bk) (by bk) (by bk) (by bk) (by bk) h176 (by bk)
                  exact h179
                · obtain ⟨W, h182⟩ := «proposition:10» A B (by bk)
                  have h184 : SS B B A D := «lemma:samesidereflexive» A D B (by bk)
                  have h185 : CO A A D := Or.inl (show A = A by bk)
                  have h187 : RA A B W := «lemma:ray4» A W B (Or.inl (show BE A W B by bk)) (by bk)
                  have h188 : SS B W A D := «lemma:sameside2» B B A D A W h184 h185 h187
                  have h190 : OS B A D F := «lemma:oppositesidesymmetric» F A D B h181
                  have h191 : OS W A D F := «lemma:planeseparation» W B A D F (by bk) h190
                  obtain ⟨U, h192⟩ := id h191
                  have h197 : CO A W B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A W B by bk)))))
                  have h200 : RA W F U := «lemma:ray4» W U F (Or.inl (show BE W U F by bk)) (by bk)
                  have h201 : SS D U A B := «lemma:sameside2» D F A B W U (by bk) h197 h200
                  have h202 : SS A A D B := «lemma:samesidereflexive» D B A (by bk)
                  have h203 : CO B D B := Or.inr (Or.inl (show B = B by bk))
                  have h207 : RA B A W := «lemma:ray4» B W A (Or.inl (show BE B W A by bk)) (by bk)
                  have h208 : SS A W D B := «lemma:sameside2» A A D B B W h202 (by bk) h207
                  obtain ⟨r, s, t, h209⟩ := id h208
                  have h213 : SS W F D B := «lemma:samesidetransitive» W A D B F (by bk) (by bk)
                  have h214 : ¬(OS W D B F) := «lemma:samenotopposite» W F D B h213
                  obtain ⟨k, g, h, h215⟩ := id h201
                  have h218 : (A = D) ∨ (A = U) ∨ (D = U) ∨ (BE D A U) ∨ (BE A D U) ∨ (BE A U D) := (show CO A D U by bk)
                  have h259 : BE A U D := by
                    rcases h218 with h220 | h225 | h230 | h238 | h245 | h257
                    · have h223 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h221
                          exact (show NE A D by bk) h220
                        exact Classical.byContradiction hf
                      exact h223
                    · have h228 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h226
                          exact (show NE A U by bk) h225
                        exact Classical.byContradiction hf
                      exact h228
                    · have h236 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h231
                          have h233 : BE W D F := by have hr := (show BE W U F by bk); subst h230; exact hr
                          have h234 : CO D B D := Or.inr (Or.inl (show D = D by bk))
                          have h235 : OS W D B F := ⟨D, h233, h234, (show NC D B W by bk)⟩
                          exact h214 h235
                        exact Classical.byContradiction hf
                      exact h236
                    · have h243 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h239
                          have h240 : CO A B A := Or.inr (Or.inl (show A = A by bk))
                          have h241 : OS D A B U := ⟨A, h238, h240, (show NC A B D by bk)⟩
                          have h242 : ¬(OS D A B U) := «lemma:samenotopposite» D U A B h201
                          exact h242 h241
                        exact Classical.byContradiction hf
                      exact h243
                    · have h255 : BE A U D := by
                        have hf : (¬(BE A U D)) → False := by
                          intro h246
                          have h247 : CO D B D := Or.inr (Or.inl (show D = D by bk))
                          have h248 : OS A D B U := ⟨D, h245, h247, (show NC D B A by bk)⟩
                          have h249 : OS W D B U := «lemma:planeseparation» W A D B U (by bk) h248
                          obtain ⟨Z, h250⟩ := id h249
                          have h253 : BE W Z F := «lemma:3.6b» W Z U F (by bk) (by bk)
                          have h254 : OS W D B F := ⟨Z, h253, (show CO D B Z by bk), (show NC D B W by bk)⟩
                          exact h214 h254
                        exact Classical.byContradiction hf
                      exact h255
                    · exact h257
                  obtain ⟨K, M, h261⟩ := «postulate:line-circle» J F P Q F U h1 h32 (by bk)
                  have h267 : EE F K F M := «lemma:radiiequal» J F P Q K M h1 (by bk) (by bk)
                  have h269 : CO U F W := Or.inr (Or.inr (Or.inr (Or.inl (show BE F U W by bk))))
                  have h271 : CO U F U := Or.inr (Or.inl (show U = U by bk))
                  have h272 : CO U F M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE U F M by bk)))))
                  have h273 : CO K M U := «lemma:collinear5» U F K M U (by bk) (by bk) h272 h271
                  have h274 : CO K M W := «lemma:collinear5» U F K M W (by bk) (by bk) h272 h269
                  have h277 : DA B F D B A D := «proposition:III.20» F A D B K M W U h21 h20 (by bk) (by bk) (by bk) h267 (by bk) (by bk) h259 h274 h273
                  exact h277
              exact h279
            · have h410 : DA B F D B A D := by
                rcases h113 with h283 | h381
                · obtain ⟨W, h284⟩ := «proposition:10» A D (by bk)
                  have h286 : SS D D A B := «lemma:samesidereflexive» A B D (by bk)
                  have h287 : CO A A B := Or.inl (show A = A by bk)
                  have h289 : RA A D W := «lemma:ray4» A W D (Or.inl (show BE A W D by bk)) (by bk)
                  have h290 : SS D W A B := «lemma:sameside2» D D A B A W h286 h287 h289
                  have h292 : OS D A B F := «lemma:oppositesidesymmetric» F A B D h281
                  have h293 : OS W A B F := «lemma:planeseparation» W D A B F (by bk) h292
                  obtain ⟨U, h294⟩ := id h293
                  have h299 : CO A W D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A W D by bk)))))
                  have h302 : RA W F U := «lemma:ray4» W U F (Or.inl (show BE W U F by bk)) (by bk)
                  have h303 : SS B U A D := «lemma:sameside2» B F A D W U (by bk) h299 h302
                  have h304 : SS A A B D := «lemma:samesidereflexive» B D A (by bk)
                  have h305 : CO D B D := Or.inr (Or.inl (show D = D by bk))
                  have h309 : RA D A W := «lemma:ray4» D W A (Or.inl (show BE D W A by bk)) (by bk)
                  have h310 : SS A W B D := «lemma:sameside2» A A B D D W h304 (by bk) h309
                  obtain ⟨r, s, t, h311⟩ := id h310
                  have h315 : SS W F B D := «lemma:samesidetransitive» W A B D F (by bk) (by bk)
                  have h316 : ¬(OS W B D F) := «lemma:samenotopposite» W F B D h315
                  obtain ⟨k, g, h, h317⟩ := id h303
                  have h320 : (A = B) ∨ (A = U) ∨ (B = U) ∨ (BE B A U) ∨ (BE A B U) ∨ (BE A U B) := (show CO A B U by bk)
                  have h361 : BE A U B := by
                    rcases h320 with h322 | h327 | h332 | h340 | h347 | h359
                    · have h325 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h323
                          exact (show NE A B by bk) h322
                        exact Classical.byContradiction hf
                      exact h325
                    · have h330 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h328
                          exact (show NE A U by bk) h327
                        exact Classical.byContradiction hf
                      exact h330
                    · have h338 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h333
                          have h335 : BE W B F := by have hr := (show BE W U F by bk); subst h332; exact hr
                          have h336 : CO B D B := Or.inr (Or.inl (show B = B by bk))
                          have h337 : OS W B D F := ⟨B, h335, h336, (show NC B D W by bk)⟩
                          exact h316 h337
                        exact Classical.byContradiction hf
                      exact h338
                    · have h345 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h341
                          have h342 : CO A D A := Or.inr (Or.inl (show A = A by bk))
                          have h343 : OS B A D U := ⟨A, h340, h342, (show NC A D B by bk)⟩
                          have h344 : ¬(OS B A D U) := «lemma:samenotopposite» B U A D h303
                          exact h344 h343
                        exact Classical.byContradiction hf
                      exact h345
                    · have h357 : BE A U B := by
                        have hf : (¬(BE A U B)) → False := by
                          intro h348
                          have h349 : CO B D B := Or.inr (Or.inl (show B = B by bk))
                          have h350 : OS A B D U := ⟨B, h347, h349, (show NC B D A by bk)⟩
                          have h351 : OS W B D U := «lemma:planeseparation» W A B D U (by bk) h350
                          obtain ⟨Z, h352⟩ := id h351
                          have h355 : BE W Z F := «lemma:3.6b» W Z U F (by bk) (by bk)
                          have h356 : OS W B D F := ⟨Z, h355, (show CO B D Z by bk), (show NC B D W by bk)⟩
                          exact h316 h356
                        exact Classical.byContradiction hf
                      exact h357
                    · exact h359
                  obtain ⟨K, M, h363⟩ := «postulate:line-circle» J F P Q F U h1 h32 (by bk)
                  have h369 : EE F K F M := «lemma:radiiequal» J F P Q K M h1 (by bk) (by bk)
                  have h371 : CO U F W := Or.inr (Or.inr (Or.inr (Or.inl (show BE F U W by bk))))
                  have h373 : CO U F U := Or.inr (Or.inl (show U = U by bk))
                  have h374 : CO U F M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE U F M by bk)))))
                  have h375 : CO K M U := «lemma:collinear5» U F K M U (by bk) (by bk) h374 h373
                  have h376 : CO K M W := «lemma:collinear5» U F K M W (by bk) (by bk) h374 h371
                  have h379 : DA B F D B A D := «proposition:III.20» F A D B K M U W h21 h20 (by bk) (by bk) (by bk) h369 (by bk) h361 (by bk) h375 h376
                  exact h379
                · have h408 : DA B F D B A D := by
                    have hf : (¬(DA B F D B A D)) → False := by
                      intro h382
                      obtain ⟨X, h383⟩ := id h281
                      have h387 : LT F X F D := ⟨X, (show BE F X D by bk), (show EE F X F X by bk)⟩
                      have h388 : LT F X P Q := «lemma:lessthancongruence» F X F D P Q h387 h28
                      have h390 : IC X J := ⟨F, P, Q, h1, Or.inr (h388)⟩
                      have h391 : BE A X B := «lemma:III.02converse» J F P Q A B X h1 h29 h2 h3 (by bk) (by bk) h390
                      have h395 : RA D F X := «lemma:ray4» D X F (Or.inl (show BE D X F by bk)) (by bk)
                      have h396 : SS F F A D := «lemma:samesidereflexive» A D F h111
                      have h397 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
                      have h398 : SS F X A D := «lemma:sameside2» F F A D D X h396 h397 h395
                      have h400 : RA A B X := «lemma:ray4» A X B (Or.inl h391) (by bk)
                      have h401 : SS B B A D := «lemma:samesidereflexive» A D B (by bk)
                      have h402 : CO A A D := Or.inl (show A = A by bk)
                      have h403 : SS B X A D := «lemma:sameside2» B B A D A X h401 h402 h400
                      have h405 : SS F B A D := «lemma:samesidetransitive» F X A D B h398 (by bk)
                      have h406 : ¬(OS F A D B) := «lemma:samenotopposite» F B A D h405
                      exact h406 (show OS F A D B by bk)
                    exact Classical.byContradiction hf
                  exact h408
              exact h410
          exact h412
      exact h414
  exact h416

end Euclid
