import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_IV_12A
import EuclidAuto.L_IV_3A
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_hypotenuseleg
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.Prop08
import EuclidAuto.Prop26A
import EuclidAuto.Prop26B
import EuclidAuto.PropIV_11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.12» (J K P Q A : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) :
    ∃ B C D E G H L M N, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (TA N G J A) ∧ (TA G H J B) ∧ (TA H L J C) ∧ (TA L M J D) ∧ (TA M N J E) ∧ (BE N A G) ∧ (BE G B H) ∧ (BE H C L) ∧ (BE L D M) ∧ (BE M E N) ∧ (EE N G G H) ∧ (EE G H H L) ∧ (EE H L L M) ∧ (EE L M M N) ∧ (EA N G H G H L) ∧ (EA G H L H L M) ∧ (EA H L M L M N) ∧ (EA L M N M N G) := by
  obtain ⟨B, C, D, E, h3⟩ := «proposition:IV.11» J K P Q A h1 h2
  have h16 : NC A B C := «lemma:equalanglesNC» E A B A B C (by bk)
  have h17 : NC B C D := «lemma:equalanglesNC» A B C B C D (by bk)
  have h18 : NC C D E := «lemma:equalanglesNC» B C D C D E (by bk)
  have h19 : NC D E A := «lemma:equalanglesNC» C D E D E A (by bk)
  have h21 : NC E A B := «lemma:equalanglesNC» A B C E A B (by bk)
  have h22 : EE A B C D := «lemma:congruencetransitive» A B B C C D (by bk) (by bk)
  have h23 : EE A B D E := «lemma:congruencetransitive» A B C D D E h22 (by bk)
  have h24 : EE A B E A := «lemma:congruencetransitive» A B D E E A h23 (by bk)
  have h25 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h26 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h27 : NE P Q := «axiom:nocollapse» K A P Q h26 h25
  have h36 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h37 : (OS E K A B) ∧ (NC E K A) := «lemma:IV.12A» J K P Q E A B h1 (by bk) h2 (by bk) (by bk) h21
  have h42 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 (by bk)
  have h43 : (OS A K B C) ∧ (NC A K B) := «lemma:IV.12A» J K P Q A B C h1 h2 (by bk) (by bk) (by bk) h16
  have h49 : EE K C P Q := «axiom:circle-center-radius» J K P Q C h1 (by bk)
  have h50 : (OS B K C D) ∧ (NC B K C) := «lemma:IV.12A» J K P Q B C D h1 (by bk) (by bk) (by bk) (by bk) h17
  have h56 : EE K D P Q := «axiom:circle-center-radius» J K P Q D h1 (by bk)
  have h57 : (OS C K D E) ∧ (NC C K D) := «lemma:IV.12A» J K P Q C D E h1 (by bk) (by bk) (by bk) (by bk) h18
  have h63 : EE K E P Q := «axiom:circle-center-radius» J K P Q E h1 (by bk)
  have h64 : (OS D K E A) ∧ (NC D K E) := «lemma:IV.12A» J K P Q D E A h1 (by bk) (by bk) h2 (by bk) h19
  obtain ⟨G, a, h67⟩ := «lemma:IV.3A» J K P Q A B h1 h2 (by bk) (by bk)
  obtain ⟨H, b, h74⟩ := «lemma:IV.3A» J K P Q B C h1 (by bk) (by bk) (by bk)
  obtain ⟨L, c, h81⟩ := «lemma:IV.3A» J K P Q C D h1 (by bk) (by bk) (by bk)
  obtain ⟨M, d, h88⟩ := «lemma:IV.3A» J K P Q D E h1 (by bk) (by bk) (by bk)
  obtain ⟨N, e, h95⟩ := «lemma:IV.3A» J K P Q E A h1 (by bk) h2 (by bk)
  have h104 : OS B K A E := «lemma:oppositesidesymmetric» E K A B (by bk)
  have h107 : CO A G N := «lemma:erectedperpendicularunique3» K A G N (by bk) (by bk)
  have h111 : CO K A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h112 : CO K K A := Or.inl (show K = K by bk)
  have h113 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h114 : SS B B K A := «lemma:samesidereflexive» K A B (by bk)
  have h116 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h117 : SS B a K A := «lemma:sameside2» B B K A A a h114 h111 h116
  have h119 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h120 : SS B G K A := «lemma:sameside2» B a K A K G h117 h112 h119
  have h123 : RA A E e := «lemma:ray4» A e E (Or.inl (show BE A e E by bk)) (by bk)
  have h124 : SS E E K A := «lemma:samesidereflexive» K A E (by bk)
  have h125 : SS E e K A := «lemma:sameside2» E E K A A e h124 h111 h123
  have h127 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr ((show BE K e N by bk)))) (by bk)
  have h128 : SS E N K A := «lemma:sameside2» E e K A K N h125 h112 h127
  have h130 : OS G K A E := «lemma:planeseparation» G B K A E (by bk) h104
  have h131 : OS E K A G := «lemma:oppositesidesymmetric» G K A E h130
  have h133 : OS N K A G := «lemma:planeseparation» N E K A G (by bk) h131
  have h134 : OS G K A N := «lemma:oppositesidesymmetric» N K A G h133
  obtain ⟨f, h135⟩ := id h134
  have h138 : CO G f N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G f N by bk)))))
  have h143 : CO G N G := Or.inr (Or.inl (show G = G by bk))
  have h150 : f = A := by
    have hf : (NE f A) → False := by
      intro h144
      have h145 : CO f A G := «lemma:collinear5» G N f A G (by bk) (by bk) (by bk) h143
      have h147 : CO A G K := «lemma:collinear4» f A G K h145 (by bk) h144
      exact nc_co_false (show NC K A G by bk) (show CO K A G by bk)
    exact Classical.byContradiction hf
  have h151 : BE G A N := by have hr := (show BE G f N by bk); subst h150; exact hr
  have h152 : RR N A K := «lemma:8.2» K A N (by bk)
  have h154 : TA N G J A := «lemma:III.16C» J K P Q A N G h1 h2 (by bk) h152
  have h157 : OS C K B A := «lemma:oppositesidesymmetric» A K B C (by bk)
  have h160 : CO B H G := «lemma:erectedperpendicularunique3» K B H G (by bk) (by bk)
  have h164 : CO K B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h165 : CO K K B := Or.inl (show K = K by bk)
  have h166 : NC K B H := «lemma:rightangleNC» K B H (by bk)
  have h167 : SS C C K B := «lemma:samesidereflexive» K B C (by bk)
  have h169 : RA B C b := «lemma:ray4» B b C (Or.inl (show BE B b C by bk)) (by bk)
  have h170 : SS C b K B := «lemma:sameside2» C C K B B b h167 h164 h169
  have h172 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr ((show BE K b H by bk)))) (by bk)
  have h173 : SS C H K B := «lemma:sameside2» C b K B K H h170 h165 h172
  have h176 : RA B A a := «lemma:ray4» B a A (Or.inl (show BE B a A by bk)) (by bk)
  have h177 : SS A A K B := «lemma:samesidereflexive» K B A (by bk)
  have h178 : SS A a K B := «lemma:sameside2» A A K B B a h177 h164 h176
  have h180 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h181 : SS A G K B := «lemma:sameside2» A a K B K G h178 h165 h180
  have h183 : OS H K B A := «lemma:planeseparation» H C K B A (by bk) h157
  have h184 : OS A K B H := «lemma:oppositesidesymmetric» H K B A h183
  have h186 : OS G K B H := «lemma:planeseparation» G A K B H (by bk) h184
  have h187 : OS H K B G := «lemma:oppositesidesymmetric» G K B H h186
  obtain ⟨g, h188⟩ := id h187
  have h191 : CO H g G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H g G by bk)))))
  have h196 : CO H G H := Or.inr (Or.inl (show H = H by bk))
  have h203 : g = B := by
    have hf : (NE g B) → False := by
      intro h197
      have h198 : CO g B H := «lemma:collinear5» H G g B H (by bk) (by bk) (by bk) h196
      have h200 : CO B H K := «lemma:collinear4» g B H K h198 (by bk) h197
      exact nc_co_false (show NC K B H by bk) (show CO K B H by bk)
    exact Classical.byContradiction hf
  have h204 : BE H B G := by have hr := (show BE H g G by bk); subst h203; exact hr
  have h205 : RR G B K := «lemma:8.2» K B G (by bk)
  have h207 : TA G H J B := «lemma:III.16C» J K P Q B G H h1 (by bk) (by bk) h205
  have h210 : OS D K C B := «lemma:oppositesidesymmetric» B K C D (by bk)
  have h213 : CO C L H := «lemma:erectedperpendicularunique3» K C L H (by bk) (by bk)
  have h217 : CO K C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h218 : CO K K C := Or.inl (show K = K by bk)
  have h219 : NC K C L := «lemma:rightangleNC» K C L (by bk)
  have h220 : SS D D K C := «lemma:samesidereflexive» K C D (by bk)
  have h222 : RA C D c := «lemma:ray4» C c D (Or.inl (show BE C c D by bk)) (by bk)
  have h223 : SS D c K C := «lemma:sameside2» D D K C C c h220 h217 h222
  have h225 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr ((show BE K c L by bk)))) (by bk)
  have h226 : SS D L K C := «lemma:sameside2» D c K C K L h223 h218 h225
  have h229 : RA C B b := «lemma:ray4» C b B (Or.inl (show BE C b B by bk)) (by bk)
  have h230 : SS B B K C := «lemma:samesidereflexive» K C B (by bk)
  have h231 : SS B b K C := «lemma:sameside2» B B K C C b h230 h217 h229
  have h233 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr ((show BE K b H by bk)))) (by bk)
  have h234 : SS B H K C := «lemma:sameside2» B b K C K H h231 h218 h233
  have h236 : OS L K C B := «lemma:planeseparation» L D K C B (by bk) h210
  have h237 : OS B K C L := «lemma:oppositesidesymmetric» L K C B h236
  have h239 : OS H K C L := «lemma:planeseparation» H B K C L (by bk) h237
  have h240 : OS L K C H := «lemma:oppositesidesymmetric» H K C L h239
  obtain ⟨h, h241⟩ := id h240
  have h244 : CO L h H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L h H by bk)))))
  have h249 : CO L H L := Or.inr (Or.inl (show L = L by bk))
  have h256 : h = C := by
    have hf : (NE h C) → False := by
      intro h250
      have h251 : CO h C L := «lemma:collinear5» L H h C L (by bk) (by bk) (by bk) h249
      have h253 : CO C L K := «lemma:collinear4» h C L K h251 (by bk) h250
      exact nc_co_false (show NC K C L by bk) (show CO K C L by bk)
    exact Classical.byContradiction hf
  have h257 : BE L C H := by have hr := (show BE L h H by bk); subst h256; exact hr
  have h258 : RR H C K := «lemma:8.2» K C H (by bk)
  have h260 : TA H L J C := «lemma:III.16C» J K P Q C H L h1 (by bk) (by bk) h258
  have h263 : OS E K D C := «lemma:oppositesidesymmetric» C K D E (by bk)
  have h266 : CO D M L := «lemma:erectedperpendicularunique3» K D M L (by bk) (by bk)
  have h270 : CO K D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h271 : CO K K D := Or.inl (show K = K by bk)
  have h272 : NC K D M := «lemma:rightangleNC» K D M (by bk)
  have h273 : SS E E K D := «lemma:samesidereflexive» K D E (by bk)
  have h275 : RA D E d := «lemma:ray4» D d E (Or.inl (show BE D d E by bk)) (by bk)
  have h276 : SS E d K D := «lemma:sameside2» E E K D D d h273 h270 h275
  have h278 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr ((show BE K d M by bk)))) (by bk)
  have h279 : SS E M K D := «lemma:sameside2» E d K D K M h276 h271 h278
  have h282 : RA D C c := «lemma:ray4» D c C (Or.inl (show BE D c C by bk)) (by bk)
  have h283 : SS C C K D := «lemma:samesidereflexive» K D C (by bk)
  have h284 : SS C c K D := «lemma:sameside2» C C K D D c h283 h270 h282
  have h286 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr ((show BE K c L by bk)))) (by bk)
  have h287 : SS C L K D := «lemma:sameside2» C c K D K L h284 h271 h286
  have h289 : OS M K D C := «lemma:planeseparation» M E K D C (by bk) h263
  have h290 : OS C K D M := «lemma:oppositesidesymmetric» M K D C h289
  have h292 : OS L K D M := «lemma:planeseparation» L C K D M (by bk) h290
  have h293 : OS M K D L := «lemma:oppositesidesymmetric» L K D M h292
  obtain ⟨i, h294⟩ := id h293
  have h297 : CO M i L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M i L by bk)))))
  have h302 : CO M L M := Or.inr (Or.inl (show M = M by bk))
  have h309 : i = D := by
    have hf : (NE i D) → False := by
      intro h303
      have h304 : CO i D M := «lemma:collinear5» M L i D M (by bk) (by bk) (by bk) h302
      have h306 : CO D M K := «lemma:collinear4» i D M K h304 (by bk) h303
      exact nc_co_false (show NC K D M by bk) (show CO K D M by bk)
    exact Classical.byContradiction hf
  have h310 : BE M D L := by have hr := (show BE M i L by bk); subst h309; exact hr
  have h311 : RR L D K := «lemma:8.2» K D L (by bk)
  have h313 : TA L M J D := «lemma:III.16C» J K P Q D L M h1 (by bk) (by bk) h311
  have h316 : OS A K E D := «lemma:oppositesidesymmetric» D K E A (by bk)
  have h319 : CO E N M := «lemma:erectedperpendicularunique3» K E N M (by bk) (by bk)
  have h323 : CO K E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h324 : CO K K E := Or.inl (show K = K by bk)
  have h325 : NC K E N := «lemma:rightangleNC» K E N (by bk)
  have h326 : SS A A K E := «lemma:samesidereflexive» K E A (by bk)
  have h328 : RA E A e := «lemma:ray4» E e A (Or.inl (show BE E e A by bk)) (by bk)
  have h329 : SS A e K E := «lemma:sameside2» A A K E E e h326 h323 h328
  have h331 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr ((show BE K e N by bk)))) (by bk)
  have h332 : SS A N K E := «lemma:sameside2» A e K E K N h329 h324 h331
  have h335 : RA E D d := «lemma:ray4» E d D (Or.inl (show BE E d D by bk)) (by bk)
  have h336 : SS D D K E := «lemma:samesidereflexive» K E D (by bk)
  have h337 : SS D d K E := «lemma:sameside2» D D K E E d h336 h323 h335
  have h339 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr ((show BE K d M by bk)))) (by bk)
  have h340 : SS D M K E := «lemma:sameside2» D d K E K M h337 h324 h339
  have h342 : OS N K E D := «lemma:planeseparation» N A K E D (by bk) h316
  have h343 : OS D K E N := «lemma:oppositesidesymmetric» N K E D h342
  have h345 : OS M K E N := «lemma:planeseparation» M D K E N (by bk) h343
  have h346 : OS N K E M := «lemma:oppositesidesymmetric» M K E N h345
  obtain ⟨j, h347⟩ := id h346
  have h350 : CO N j M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE N j M by bk)))))
  have h355 : CO N M N := Or.inr (Or.inl (show N = N by bk))
  have h362 : j = E := by
    have hf : (NE j E) → False := by
      intro h356
      have h357 : CO j E N := «lemma:collinear5» N M j E N (by bk) (by bk) (by bk) h355
      have h359 : CO E N K := «lemma:collinear4» j E N K h357 (by bk) h356
      exact nc_co_false (show NC K E N by bk) (show CO K E N by bk)
    exact Classical.byContradiction hf
  have h363 : BE N E M := by have hr := (show BE N j M by bk); subst h362; exact hr
  have h364 : RR M E K := «lemma:8.2» K E M (by bk)
  have h366 : TA M N J E := «lemma:III.16C» J K P Q E M N h1 (by bk) (by bk) h364
  have h367 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 (by bk)
  have h371 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h36 (by bk)
  have h376 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h378 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h379 : NC A a K := «lemma:rightangleNC» A a K (by bk)
  have h381 : TR K A a := (show NC K A a by bk)
  have h384 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h385 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h387 : TR G K A := (show NC G K A by bk)
  have h391 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h393 : EE A G B G := «lemma:hypotenuseleg» K A G K B G (by bk) (by bk) (by bk) h371
  have h395 : TR K A B := (show NC K A B by bk)
  have h402 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h403 : EA A K a A K G := «lemma:equalangleshelper» A K a A K a A G (by bk) h402 h384
  have h407 : EE K B K A := «lemma:congruencetransitive» K B P Q K A h367 (by bk)
  have h408 : EE K C K B := «lemma:congruencetransitive» K C P Q K B h49 (by bk)
  have h410 : EE K B K C := «lemma:congruencetransitive» K B P Q K C h367 (by bk)
  have h415 : RA B C b := «lemma:ray4» B b C (Or.inl (show BE B b C by bk)) (by bk)
  have h417 : RA B K K := «lemma:ray4» B K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h418 : NC B b K := «lemma:rightangleNC» B b K (by bk)
  have h420 : TR K B b := (show NC K B b by bk)
  have h423 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr ((show BE K b H by bk)))) (by bk)
  have h424 : NC K B H := «lemma:rightangleNC» K B H (by bk)
  have h426 : TR H K B := (show NC H K B by bk)
  have h430 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h432 : EE B H C H := «lemma:hypotenuseleg» K B H K C H (by bk) (by bk) (by bk) h410
  have h435 : TR K B C := (show NC K B C by bk)
  have h437 : (EA B K C A K B) ∧ (EA C B K B A K) ∧ (EA K C B K B A) := «proposition:08» K B C K A B h435 h395 h407 h408 (by bk)
  have h441 : EA K B C B A K := «lemma:equalanglestransitive» K B C C B K B A K (by bk) (by bk)
  have h444 : EA K B C K A B := «lemma:equalanglestransitive» K B C B A K K A B h441 (by bk)
  have h447 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h448 : EA K B C K A a := «lemma:equalangleshelper» K B C K A B K a h444 h378 h447
  have h450 : EA K A a K B b := «lemma:equalangleshelper» K A a K B C K b (by bk) h417 h415
  have h452 : EA B b K A a K := «lemma:Euclid4» B b K A a K (by bk) (by bk)
  have h453 : NC A a K := «lemma:rightangleNC» A a K (by bk)
  have h455 : TR K A a := (show NC K A a by bk)
  have h456 : (EE B b A a) ∧ (EE K b K a) ∧ (EA B K b A K a) := «proposition:26B» K B b K A a h420 h455 (by bk) h452 h407
  have h459 : EA A K a B K H := «lemma:equalangleshelper» A K a B K b B H (by bk) h430 h423
  have h463 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h466 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h467 : EA B K H A K G := «lemma:equalangleshelper» B K H A K a A G (by bk) h466 h463
  have h470 : EA H K B A K G := «lemma:equalanglestransitive» H K B B K H A K G (by bk) h467
  have h473 : EA H K B G K A := «lemma:equalanglestransitive» H K B A K G G K A h470 (by bk)
  have h474 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h476 : TR G K A := (show NC G K A by bk)
  have h477 : EA K B H K A G := «lemma:Euclid4» K B H K A G (by bk) (by bk)
  have h478 : (EE H K G K) ∧ (EE H B G A) ∧ (EA K H B K G A) := «proposition:26A» H K B G K A h426 h476 h473 h477 h407
  have h480 : EE K C K A := «lemma:congruencetransitive» K C K B K A h408 h407
  have h481 : EE K D K B := «lemma:congruencetransitive» K D P Q K B h56 (by bk)
  have h483 : EE K C K D := «lemma:congruencetransitive» K C P Q K D h49 (by bk)
  have h484 : NE C K := («lemma:NCdistinct» C K D (by bk)).1
  have h488 : RA C D c := «lemma:ray4» C c D (Or.inl (show BE C c D by bk)) (by bk)
  have h490 : RA C K K := «lemma:ray4» C K K (Or.inr (Or.inl (show K = K by bk))) h484
  have h491 : NC C c K := «lemma:rightangleNC» C c K (by bk)
  have h493 : TR K C c := (show NC K C c by bk)
  have h496 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr ((show BE K c L by bk)))) (by bk)
  have h497 : NC K C L := «lemma:rightangleNC» K C L (by bk)
  have h499 : TR L K C := (show NC L K C by bk)
  have h500 : NE K C := («lemma:NCdistinct» K C L h497).1
  have h503 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl (show C = C by bk))) h500
  have h505 : EE C L D L := «lemma:hypotenuseleg» K C L K D L (by bk) (by bk) (by bk) h483
  have h508 : TR K C D := (show NC K C D by bk)
  have h510 : (EA C K D A K B) ∧ (EA D C K B A K) ∧ (EA K D C K B A) := «proposition:08» K C D K A B h508 h395 h480 h481 (by bk)
  have h514 : EA K C D B A K := «lemma:equalanglestransitive» K C D D C K B A K (by bk) (by bk)
  have h517 : EA K C D K A B := «lemma:equalanglestransitive» K C D B A K K A B h514 (by bk)
  have h520 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h521 : EA K C D K A a := «lemma:equalangleshelper» K C D K A B K a h517 h378 h520
  have h523 : EA K A a K C c := «lemma:equalangleshelper» K A a K C D K c (by bk) h490 h488
  have h525 : EA C c K A a K := «lemma:Euclid4» C c K A a K (by bk) (by bk)
  have h526 : NC A a K := «lemma:rightangleNC» A a K (by bk)
  have h528 : TR K A a := (show NC K A a by bk)
  have h529 : (EE C c A a) ∧ (EE K c K a) ∧ (EA C K c A K a) := «proposition:26B» K C c K A a h493 h528 (by bk) h525 h480
  have h532 : EA A K a C K L := «lemma:equalangleshelper» A K a C K c C L (by bk) h503 h496
  have h536 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h539 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h540 : EA C K L A K G := «lemma:equalangleshelper» C K L A K a A G (by bk) h539 h536
  have h543 : EA L K C A K G := «lemma:equalanglestransitive» L K C C K L A K G (by bk) h540
  have h546 : EA L K C G K A := «lemma:equalanglestransitive» L K C A K G G K A h543 (by bk)
  have h547 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h549 : TR G K A := (show NC G K A by bk)
  have h550 : EA K C L K A G := «lemma:Euclid4» K C L K A G (by bk) (by bk)
  have h551 : (EE L K G K) ∧ (EE L C G A) ∧ (EA K L C K G A) := «proposition:26A» L K C G K A h499 h549 h546 h550 h480
  have h553 : EE K D K A := «lemma:congruencetransitive» K D K B K A h481 h407
  have h554 : EE K E K B := «lemma:congruencetransitive» K E P Q K B h63 (by bk)
  have h556 : EE K D K E := «lemma:congruencetransitive» K D P Q K E h56 (by bk)
  have h557 : NE D K := («lemma:NCdistinct» D K E (by bk)).1
  have h561 : RA D E d := «lemma:ray4» D d E (Or.inl (show BE D d E by bk)) (by bk)
  have h563 : RA D K K := «lemma:ray4» D K K (Or.inr (Or.inl (show K = K by bk))) h557
  have h564 : NC D d K := «lemma:rightangleNC» D d K (by bk)
  have h566 : TR K D d := (show NC K D d by bk)
  have h569 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr ((show BE K d M by bk)))) (by bk)
  have h570 : NC K D M := «lemma:rightangleNC» K D M (by bk)
  have h572 : TR M K D := (show NC M K D by bk)
  have h573 : NE K D := («lemma:NCdistinct» K D M h570).1
  have h576 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl (show D = D by bk))) h573
  have h578 : EE D M E M := «lemma:hypotenuseleg» K D M K E M (by bk) (by bk) (by bk) h556
  have h581 : TR K D E := (show NC K D E by bk)
  have h583 : (EA D K E A K B) ∧ (EA E D K B A K) ∧ (EA K E D K B A) := «proposition:08» K D E K A B h581 h395 h553 h554 (by bk)
  have h587 : EA K D E B A K := «lemma:equalanglestransitive» K D E E D K B A K (by bk) (by bk)
  have h590 : EA K D E K A B := «lemma:equalanglestransitive» K D E B A K K A B h587 (by bk)
  have h593 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h594 : EA K D E K A a := «lemma:equalangleshelper» K D E K A B K a h590 h378 h593
  have h596 : EA K A a K D d := «lemma:equalangleshelper» K A a K D E K d (by bk) h563 h561
  have h598 : EA D d K A a K := «lemma:Euclid4» D d K A a K (by bk) (by bk)
  have h599 : NC A a K := «lemma:rightangleNC» A a K (by bk)
  have h601 : TR K A a := (show NC K A a by bk)
  have h602 : (EE D d A a) ∧ (EE K d K a) ∧ (EA D K d A K a) := «proposition:26B» K D d K A a h566 h601 (by bk) h598 h553
  have h605 : EA A K a D K M := «lemma:equalangleshelper» A K a D K d D M (by bk) h576 h569
  have h609 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h612 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h613 : EA D K M A K G := «lemma:equalangleshelper» D K M A K a A G (by bk) h612 h609
  have h616 : EA M K D A K G := «lemma:equalanglestransitive» M K D D K M A K G (by bk) h613
  have h619 : EA M K D G K A := «lemma:equalanglestransitive» M K D A K G G K A h616 (by bk)
  have h620 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h622 : TR G K A := (show NC G K A by bk)
  have h623 : EA K D M K A G := «lemma:Euclid4» K D M K A G (by bk) (by bk)
  have h624 : (EE M K G K) ∧ (EE M D G A) ∧ (EA K M D K G A) := «proposition:26A» M K D G K A h572 h622 h619 h623 h553
  have h626 : EE K E K A := «lemma:congruencetransitive» K E K B K A h554 h407
  have h627 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h36 (by bk)
  have h629 : EE K E K A := «lemma:congruencetransitive» K E K B K A h554 h407
  have h630 : NE E K := («lemma:NCdistinct» E K A (by bk)).1
  have h634 : RA E A e := «lemma:ray4» E e A (Or.inl (show BE E e A by bk)) (by bk)
  have h636 : RA E K K := «lemma:ray4» E K K (Or.inr (Or.inl (show K = K by bk))) h630
  have h637 : NC E e K := «lemma:rightangleNC» E e K (by bk)
  have h639 : TR K E e := (show NC K E e by bk)
  have h642 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr ((show BE K e N by bk)))) (by bk)
  have h643 : NC K E N := «lemma:rightangleNC» K E N (by bk)
  have h645 : TR N K E := (show NC N K E by bk)
  have h646 : NE K E := («lemma:NCdistinct» K E N h643).1
  have h649 : RA K E E := «lemma:ray4» K E E (Or.inr (Or.inl (show E = E by bk))) h646
  have h651 : EE E N A N := «lemma:hypotenuseleg» K E N K A N (by bk) (by bk) (by bk) h629
  have h654 : TR K E A := (show NC K E A by bk)
  have h656 : (EA E K A A K B) ∧ (EA A E K B A K) ∧ (EA K A E K B A) := «proposition:08» K E A K A B h654 h395 h629 h627 (by bk)
  have h660 : EA K E A B A K := «lemma:equalanglestransitive» K E A A E K B A K (by bk) (by bk)
  have h663 : EA K E A K A B := «lemma:equalanglestransitive» K E A B A K K A B h660 (by bk)
  have h666 : RA A B a := «lemma:ray4» A a B (Or.inl (show BE A a B by bk)) (by bk)
  have h667 : EA K E A K A a := «lemma:equalangleshelper» K E A K A B K a h663 h378 h666
  have h669 : EA K A a K E e := «lemma:equalangleshelper» K A a K E A K e (by bk) h636 h634
  have h671 : EA E e K A a K := «lemma:Euclid4» E e K A a K (by bk) (by bk)
  have h672 : NC A a K := «lemma:rightangleNC» A a K (by bk)
  have h674 : TR K A a := (show NC K A a by bk)
  have h675 : (EE E e A a) ∧ (EE K e K a) ∧ (EA E K e A K a) := «proposition:26B» K E e K A a h639 h674 (by bk) h671 h629
  have h678 : EA A K a E K N := «lemma:equalangleshelper» A K a E K e E N (by bk) h649 h642
  have h682 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr ((show BE K a G by bk)))) (by bk)
  have h685 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h686 : EA E K N A K G := «lemma:equalangleshelper» E K N A K a A G (by bk) h685 h682
  have h689 : EA N K E A K G := «lemma:equalanglestransitive» N K E E K N A K G (by bk) h686
  have h692 : EA N K E G K A := «lemma:equalanglestransitive» N K E A K G G K A h689 (by bk)
  have h693 : NC K A G := «lemma:rightangleNC» K A G (by bk)
  have h695 : TR G K A := (show NC G K A by bk)
  have h696 : EA K E N K A G := «lemma:Euclid4» K E N K A G (by bk) (by bk)
  have h697 : (EE N K G K) ∧ (EE N E G A) ∧ (EA K N E K G A) := «proposition:26A» N K E G K A h645 h695 h692 h696 h629
  have h701 : EE B G G A := «lemma:congruencetransitive» B G A G G A (by bk) (by bk)
  have h705 : EE C H G A := «lemma:congruencetransitive» C H B H G A (by bk) (by bk)
  have h706 : EE H C G A := («lemma:congruenceflip» C H G A h705).2.1
  have h709 : EE D L G A := «lemma:congruencetransitive» D L C L G A (by bk) (by bk)
  have h710 : EE L D G A := («lemma:congruenceflip» D L G A h709).2.1
  have h713 : EE E M G A := «lemma:congruencetransitive» E M D M G A (by bk) (by bk)
  have h714 : EE M E G A := («lemma:congruenceflip» E M G A h713).2.1
  have h717 : EE A N G A := «lemma:congruencetransitive» A N E N G A (by bk) (by bk)
  have h718 : EE N A G A := («lemma:congruenceflip» A N G A h717).2.1
  have h721 : EE G B N A := «lemma:congruencetransitive» G B G A N A (by bk) (by bk)
  have h722 : EE B H A G := «lemma:congruencetransitive» B H G A A G (by bk) (by bk)
  have h723 : EE G H N G := «cn:sumofparts» G B N A H G h721 h722 (by bk) (by bk)
  have h724 : EE H C N A := «lemma:congruencetransitive» H C G A N A h706 (by bk)
  have h725 : EE C L A G := «lemma:congruencetransitive» C L G A A G (by bk) (by bk)
  have h726 : EE H L N G := «cn:sumofparts» H C N A L G h724 h725 (by bk) (by bk)
  have h727 : EE L D N A := «lemma:congruencetransitive» L D G A N A h710 (by bk)
  have h728 : EE D M A G := «lemma:congruencetransitive» D M G A A G (by bk) (by bk)
  have h729 : EE L M N G := «cn:sumofparts» L D N A M G h727 h728 (by bk) (by bk)
  have h730 : EE M E N A := «lemma:congruencetransitive» M E G A N A h714 (by bk)
  have h731 : EE E N A G := «lemma:congruencetransitive» E N G A A G (by bk) (by bk)
  have h732 : EE M N N G := «cn:sumofparts» M E N A N G h730 h731 (by bk) (by bk)
  have h734 : RR K a A := «lemma:8.2» A a K (by bk)
  have h735 : CO K a G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K a G by bk)))))
  have h738 : RR G a A := «lemma:collinearright» K a A G h734 h735 (by bk)
  have h739 : NC G a A := «lemma:rightangleNC» G a A h738
  have h741 : CO A a B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A a B by bk)))))
  have h744 : CO a A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h745 : NC A B G := «lemma:NChelper» a A G A B (by bk) h744 (by bk) (by bk)
  have h747 : TR G A B := (show NC G A B by bk)
  have h754 : RA G A N := «lemma:ray4» G N A (Or.inr (Or.inr ((show BE G A N by bk)))) (by bk)
  have h757 : RA G B H := «lemma:ray4» G H B (Or.inr (Or.inr ((show BE G B H by bk)))) (by bk)
  have h758 : EA A G B N G H := «lemma:equalangleshelper» A G B A G B N H (by bk) h754 h757
  have h760 : EA N G H A G B := «lemma:equalanglestransitive» N G H A G B A G B (by bk) (by bk)
  have h761 : RR K b B := «lemma:8.2» B b K (by bk)
  have h762 : CO K b H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K b H by bk)))))
  have h765 : RR H b B := «lemma:collinearright» K b B H h761 h762 (by bk)
  have h766 : NC H b B := «lemma:rightangleNC» H b B h765
  have h768 : CO B b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B b C by bk)))))
  have h771 : CO b B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h772 : NC B C H := «lemma:NChelper» b B H B C (by bk) h771 (by bk) (by bk)
  have h774 : TR H B C := (show NC H B C by bk)
  have h777 : EE H C G B := «lemma:congruencetransitive» H C G A G B h706 (by bk)
  have h779 : (EA B H C A G B) ∧ (EA C B H B A G) ∧ (EA H C B G B A) := «proposition:08» H B C G A B h774 h747 (by bk) h777 (by bk)
  have h786 : RA H B G := «lemma:ray4» H G B (Or.inr (Or.inr ((show BE H B G by bk)))) (by bk)
  have h789 : RA H C L := «lemma:ray4» H L C (Or.inr (Or.inr ((show BE H C L by bk)))) (by bk)
  have h790 : EA B H C G H L := «lemma:equalangleshelper» B H C B H C G L (by bk) h786 h789
  have h792 : EA G H L A G B := «lemma:equalanglestransitive» G H L B H C A G B (by bk) (by bk)
  have h793 : RR K c C := «lemma:8.2» C c K (by bk)
  have h794 : CO K c L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K c L by bk)))))
  have h797 : RR L c C := «lemma:collinearright» K c C L h793 h794 (by bk)
  have h798 : NC L c C := «lemma:rightangleNC» L c C h797
  have h800 : CO C c D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C c D by bk)))))
  have h803 : CO c C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h804 : NC C D L := «lemma:NChelper» c C L C D (by bk) h803 (by bk) (by bk)
  have h806 : TR L C D := (show NC L C D by bk)
  have h808 : EE L D G B := «lemma:congruencetransitive» L D G A G B h710 (by bk)
  have h810 : (EA C L D A G B) ∧ (EA D C L B A G) ∧ (EA L D C G B A) := «proposition:08» L C D G A B h806 h747 (by bk) h808 (by bk)
  have h817 : RA L C H := «lemma:ray4» L H C (Or.inr (Or.inr ((show BE L C H by bk)))) (by bk)
  have h820 : RA L D M := «lemma:ray4» L M D (Or.inr (Or.inr ((show BE L D M by bk)))) (by bk)
  have h821 : EA C L D H L M := «lemma:equalangleshelper» C L D C L D H M (by bk) h817 h820
  have h823 : EA H L M A G B := «lemma:equalanglestransitive» H L M C L D A G B (by bk) (by bk)
  have h824 : RR K d D := «lemma:8.2» D d K (by bk)
  have h825 : CO K d M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K d M by bk)))))
  have h828 : RR M d D := «lemma:collinearright» K d D M h824 h825 (by bk)
  have h829 : NC M d D := «lemma:rightangleNC» M d D h828
  have h831 : CO D d E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D d E by bk)))))
  have h834 : CO d D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h835 : NC D E M := «lemma:NChelper» d D M D E (by bk) h834 (by bk) (by bk)
  have h837 : TR M D E := (show NC M D E by bk)
  have h839 : EE M E G B := «lemma:congruencetransitive» M E G A G B h714 (by bk)
  have h841 : (EA D M E A G B) ∧ (EA E D M B A G) ∧ (EA M E D G B A) := «proposition:08» M D E G A B h837 h747 (by bk) h839 (by bk)
  have h848 : RA M D L := «lemma:ray4» M L D (Or.inr (Or.inr ((show BE M D L by bk)))) (by bk)
  have h851 : RA M E N := «lemma:ray4» M N E (Or.inr (Or.inr ((show BE M E N by bk)))) (by bk)
  have h852 : EA D M E L M N := «lemma:equalangleshelper» D M E D M E L N (by bk) h848 h851
  have h854 : EA L M N A G B := «lemma:equalanglestransitive» L M N D M E A G B (by bk) (by bk)
  have h855 : RR K e E := «lemma:8.2» E e K (by bk)
  have h856 : CO K e N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K e N by bk)))))
  have h859 : RR N e E := «lemma:collinearright» K e E N h855 h856 (by bk)
  have h860 : NC N e E := «lemma:rightangleNC» N e E h859
  have h862 : CO E e A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E e A by bk)))))
  have h865 : CO e E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h866 : NC E A N := «lemma:NChelper» e E N E A (by bk) h865 (by bk) (by bk)
  have h868 : TR N E A := (show NC N E A by bk)
  have h870 : EE N A G B := «lemma:congruencetransitive» N A G A G B h718 (by bk)
  have h872 : (EA E N A A G B) ∧ (EA A E N B A G) ∧ (EA N A E G B A) := «proposition:08» N E A G A B h868 h747 (by bk) h870 (by bk)
  have h879 : RA N E M := «lemma:ray4» N M E (Or.inr (Or.inr ((show BE N E M by bk)))) (by bk)
  have h882 : RA N A G := «lemma:ray4» N G A (Or.inr (Or.inr ((show BE N A G by bk)))) (by bk)
  have h883 : EA E N A M N G := «lemma:equalangleshelper» E N A E N A M G (by bk) h879 h882
  have h885 : EA M N G A G B := «lemma:equalanglestransitive» M N G E N A A G B (by bk) (by bk)
  have h890 : EE G H H L := «lemma:congruencetransitive» G H N G H L (by bk) (by bk)
  have h893 : EE H L L M := «lemma:congruencetransitive» H L N G L M (by bk) (by bk)
  have h896 : EE L M M N := «lemma:congruencetransitive» L M N G M N (by bk) (by bk)
  have h899 : EA N G H G H L := «lemma:equalanglestransitive» N G H A G B G H L h760 (by bk)
  have h902 : EA G H L H L M := «lemma:equalanglestransitive» G H L A G B H L M (by bk) (by bk)
  have h905 : EA H L M L M N := «lemma:equalanglestransitive» H L M A G B L M N (by bk) (by bk)
  have h908 : EA L M N M N G := «lemma:equalanglestransitive» L M N A G B M N G (by bk) (by bk)
  exact ⟨B, C, D, E, G, H, L, M, N, (show (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (TA N G J A) ∧ (TA G H J B) ∧ (TA H L J C) ∧ (TA L M J D) ∧ (TA M N J E) ∧ (BE N A G) ∧ (BE G B H) ∧ (BE H C L) ∧ (BE L D M) ∧ (BE M E N) ∧ (EE N G G H) ∧ (EE G H H L) ∧ (EE H L L M) ∧ (EE L M M N) ∧ (EA N G H G H L) ∧ (EA G H L H L M) ∧ (EA H L M L M N) ∧ (EA L M N M N G) by bk)⟩

end Euclid
