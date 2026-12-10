import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_IV_3A
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_angleaddition
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.Prop06
import EuclidAuto.Prop11
import EuclidAuto.Prop26B
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.7» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) :
    ∃ B C D F G H K, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (TA F G J A) ∧ (TA G H J B) ∧ (TA H K J C) ∧ (TA K F J D) ∧ (BE F A G) ∧ (BE G B H) ∧ (BE H C K) ∧ (BE K D F) ∧ (SQ F G H K) := by
  have h3 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h2
  have h5 : EE E A P Q := «axiom:circle-center-radius» J E P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» E A P Q h3 h5
  have h9 : IC E J := ⟨E, P, Q, h1, Or.inl (show E = E by bk)⟩
  obtain ⟨a, C, h10⟩ := «postulate:line-circle» J E P Q E A h1 h9 (by bk)
  obtain ⟨t, h13⟩ := «proposition:11» A E C (by bk)
  have h14 : NC A E t := «lemma:rightangleNC» A E t h13
  obtain ⟨B, D, h17⟩ := «postulate:line-circle» J E P Q E t h1 h9 (by bk)
  have h23 : NE E B := «lemma:centernotoncircle» J E P Q B h1 (by bk)
  have h25 : RR t E A := «lemma:8.2» A E t h13
  have h26 : RR B E A := «lemma:collinearright» t E A B h25 (by bk) (by bk)
  have h27 : RR A E B := «lemma:8.2» B E A h26
  have h28 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E C by bk)))))
  have h31 : RR C E B := «lemma:collinearright» A E B C h27 h28 (by bk)
  have h32 : RR B E C := «lemma:8.2» C E B h31
  have h33 : CO B E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E D by bk)))))
  have h36 : RR D E C := «lemma:collinearright» B E C D h32 h33 (by bk)
  have h37 : RR C E D := «lemma:8.2» D E C h36
  have h38 : RR D E A := «lemma:collinearright» B E A D h26 h33 (by bk)
  have h41 : NC A E B := «lemma:rightangleNC» A E B h27
  have h42 : NC B E C := «lemma:rightangleNC» B E C h32
  have h43 : NC C E D := «lemma:rightangleNC» C E D h37
  have h44 : NC D E A := «lemma:rightangleNC» D E A h38
  obtain ⟨G, x, h46⟩ := «lemma:IV.3A» J E P Q A B h1 h2 (by bk) h41
  have h53 : NC E A G := «lemma:rightangleNC» E A G (by bk)
  have h55 : TR E G A := (show NC E G A by bk)
  have h56 : NC E B G := «lemma:rightangleNC» E B G (by bk)
  have h58 : TR E G B := (show NC E G B by bk)
  have h60 : EA E G A B G E := «lemma:equalanglestransitive» E G A A G E B G E (by bk) (by bk)
  have h63 : EA E G A E G B := «lemma:equalanglestransitive» E G A B G E E G B h60 (by bk)
  have h64 : RR G A E := «lemma:8.2» E A G (by bk)
  have h65 : RR G B E := «lemma:8.2» E B G (by bk)
  have h66 : EA G A E G B E := «lemma:Euclid4» G A E G B E h64 h65
  have h68 : (EE G A G B) ∧ (EE E A E B) ∧ (EA G E A G E B) := «proposition:26B» E G A E G B h55 h58 h63 h66 (by bk)
  have h73 : RA E G x := «lemma:ray4» E x G (Or.inl (show BE E x G by bk)) (by bk)
  have h78 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) h3
  have h79 : EA A E G A E x := «lemma:equalangleshelper» A E G A E G A x (by bk) h78 h73
  have h84 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) h23
  have h85 : EA G E B x E B := «lemma:equalangleshelper» G E B G E B x B (by bk) h73 h84
  have h86 : AS A E G G E B A E B := ⟨x, h79, h85, (show BE A x B by bk)⟩
  obtain ⟨p, h88⟩ := «lemma:extension» G A G A (by bk) (by bk)
  have h90 : AS A E G E G A E A p := «proposition:32» E G A p h55 (by bk)
  have h91 : CO G A p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G A p by bk)))))
  have h94 : RR p A E := «lemma:collinearright» G A E p h64 h91 (by bk)
  have h95 : RR E A p := «lemma:8.2» p A E h94
  have h96 : EA A E B E A p := «lemma:Euclid4» A E B E A p h27 h95
  have h97 : AS A E G G E B E A p := «lemma:anglesumcongruence» A E G G E B A E B E A p h86 h96
  have h98 : EA E G A G E B := «lemma:anglesubtraction» A E G E G A E A p G E B h90 h97
  have h100 : EA A E G G E B := «lemma:equalanglestransitive» A E G G E A G E B (by bk) (by bk)
  have h102 : EA E G A A E G := «lemma:equalanglestransitive» E G A G E B A E G h98 (by bk)
  have h104 : EA A E G A G E := «lemma:equalanglestransitive» A E G E G A A G E (by bk) (by bk)
  have h105 : TR A E G := (show NC A E G by bk)
  have h106 : EE A E A G := «proposition:06» A E G h105 h104
  have h110 : RA G E x := «lemma:ray4» G x E (Or.inl (show BE G x E by bk)) (by bk)
  have h114 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h115 : EA A G E A G x := «lemma:equalangleshelper» A G E A G E A x (by bk) h114 h110
  have h119 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h120 : EA E G B x G B := «lemma:equalangleshelper» E G B E G B x B (by bk) h110 h119
  have h121 : AS A G E E G B A G B := ⟨x, h115, h120, (show BE A x B by bk)⟩
  have h122 : EA G E B A G E := «lemma:equalanglestransitive» G E B A E G A G E (by bk) h104
  have h123 : EA G E B B G E := «lemma:equalanglestransitive» G E B A G E B G E h122 (by bk)
  have h124 : EA G E B E G B := «lemma:equalanglestransitive» G E B B G E E G B h123 (by bk)
  have h125 : EA A E B A G B := «lemma:angleaddition» A E G G E B A E B A G E E G B A G B h86 h104 h124 h121
  have h127 : RR A G B := «lemma:equaltorightisright» A E B A G B h27 (by bk)
  have h130 : RA A B x := «lemma:ray4» A x B (Or.inl (show BE A x B by bk)) (by bk)
  have h131 : CO E A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h133 : SS B B E A := «lemma:samesidereflexive» E A B (by bk)
  have h134 : SS B x E A := «lemma:sameside2» B B E A A x h133 h131 h130
  have h135 : CO E E A := Or.inl (show E = E by bk)
  have h138 : RA E x G := «lemma:ray4» E G x (Or.inr (Or.inr ((show BE E x G by bk)))) (by bk)
  have h139 : SS B G E A := «lemma:sameside2» B x E A E G h134 h135 h138
  have h143 : RA B A x := «lemma:ray4» B x A (Or.inl (show BE B x A by bk)) (by bk)
  have h144 : CO E B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h146 : SS A A E B := «lemma:samesidereflexive» E B A (by bk)
  have h147 : SS A x E B := «lemma:sameside2» A A E B B x h146 h144 h143
  have h148 : CO E E B := Or.inl (show E = E by bk)
  have h149 : SS A G E B := «lemma:sameside2» A x E B E G h147 h148 h138
  obtain ⟨H, y, h150⟩ := «lemma:IV.3A» J E P Q B C h1 (by bk) (by bk) h42
  have h157 : NC E B H := «lemma:rightangleNC» E B H (by bk)
  have h159 : TR E H B := (show NC E H B by bk)
  have h160 : NC E C H := «lemma:rightangleNC» E C H (by bk)
  have h162 : TR E H C := (show NC E H C by bk)
  have h164 : EA E H B C H E := «lemma:equalanglestransitive» E H B B H E C H E (by bk) (by bk)
  have h167 : EA E H B E H C := «lemma:equalanglestransitive» E H B C H E E H C h164 (by bk)
  have h168 : RR H B E := «lemma:8.2» E B H (by bk)
  have h169 : RR H C E := «lemma:8.2» E C H (by bk)
  have h170 : EA H B E H C E := «lemma:Euclid4» H B E H C E h168 h169
  have h172 : (EE H B H C) ∧ (EE E B E C) ∧ (EA H E B H E C) := «proposition:26B» E H B E H C h159 h162 h167 h170 (by bk)
  have h177 : RA E H y := «lemma:ray4» E y H (Or.inl (show BE E y H by bk)) (by bk)
  have h182 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) h23
  have h183 : EA B E H B E y := «lemma:equalangleshelper» B E H B E H B y (by bk) h182 h177
  have h188 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h189 : EA H E C y E C := «lemma:equalangleshelper» H E C H E C y C (by bk) h177 h188
  have h190 : AS B E H H E C B E C := ⟨y, h183, h189, (show BE B y C by bk)⟩
  obtain ⟨q, h192⟩ := «lemma:extension» H B H B (by bk) (by bk)
  have h194 : AS B E H E H B E B q := «proposition:32» E H B q h159 (by bk)
  have h195 : CO H B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H B q by bk)))))
  have h198 : RR q B E := «lemma:collinearright» H B E q h168 h195 (by bk)
  have h199 : RR E B q := «lemma:8.2» q B E h198
  have h200 : EA B E C E B q := «lemma:Euclid4» B E C E B q h32 h199
  have h201 : AS B E H H E C E B q := «lemma:anglesumcongruence» B E H H E C B E C E B q h190 h200
  have h202 : EA E H B H E C := «lemma:anglesubtraction» B E H E H B E B q H E C h194 h201
  have h204 : EA B E H H E C := «lemma:equalanglestransitive» B E H H E B H E C (by bk) (by bk)
  have h206 : EA E H B B E H := «lemma:equalanglestransitive» E H B H E C B E H h202 (by bk)
  have h208 : EA B E H B H E := «lemma:equalanglestransitive» B E H E H B B H E (by bk) (by bk)
  have h209 : TR B E H := (show NC B E H by bk)
  have h210 : EE B E B H := «proposition:06» B E H h209 h208
  have h214 : RA H E y := «lemma:ray4» H y E (Or.inl (show BE H y E by bk)) (by bk)
  have h218 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h219 : EA B H E B H y := «lemma:equalangleshelper» B H E B H E B y (by bk) h218 h214
  have h223 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h224 : EA E H C y H C := «lemma:equalangleshelper» E H C E H C y C (by bk) h214 h223
  have h225 : AS B H E E H C B H C := ⟨y, h219, h224, (show BE B y C by bk)⟩
  have h226 : EA H E C B H E := «lemma:equalanglestransitive» H E C B E H B H E (by bk) h208
  have h227 : EA H E C C H E := «lemma:equalanglestransitive» H E C B H E C H E h226 (by bk)
  have h228 : EA H E C E H C := «lemma:equalanglestransitive» H E C C H E E H C h227 (by bk)
  have h229 : EA B E C B H C := «lemma:angleaddition» B E H H E C B E C B H E E H C B H C h190 h208 h228 h225
  have h231 : RR B H C := «lemma:equaltorightisright» B E C B H C h32 (by bk)
  have h234 : RA B C y := «lemma:ray4» B y C (Or.inl (show BE B y C by bk)) (by bk)
  have h235 : CO E B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h237 : SS C C E B := «lemma:samesidereflexive» E B C (by bk)
  have h238 : SS C y E B := «lemma:sameside2» C C E B B y h237 h235 h234
  have h239 : CO E E B := Or.inl (show E = E by bk)
  have h242 : RA E y H := «lemma:ray4» E H y (Or.inr (Or.inr ((show BE E y H by bk)))) (by bk)
  have h243 : SS C H E B := «lemma:sameside2» C y E B E H h238 h239 h242
  have h247 : RA C B y := «lemma:ray4» C y B (Or.inl (show BE C y B by bk)) (by bk)
  have h248 : CO E C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h250 : SS B B E C := «lemma:samesidereflexive» E C B (by bk)
  have h251 : SS B y E C := «lemma:sameside2» B B E C C y h250 h248 h247
  have h252 : CO E E C := Or.inl (show E = E by bk)
  have h253 : SS B H E C := «lemma:sameside2» B y E C E H h251 h252 h242
  obtain ⟨K, z, h254⟩ := «lemma:IV.3A» J E P Q C D h1 (by bk) (by bk) h43
  have h261 : NC E C K := «lemma:rightangleNC» E C K (by bk)
  have h263 : TR E K C := (show NC E K C by bk)
  have h264 : NC E D K := «lemma:rightangleNC» E D K (by bk)
  have h266 : TR E K D := (show NC E K D by bk)
  have h268 : EA E K C D K E := «lemma:equalanglestransitive» E K C C K E D K E (by bk) (by bk)
  have h271 : EA E K C E K D := «lemma:equalanglestransitive» E K C D K E E K D h268 (by bk)
  have h272 : RR K C E := «lemma:8.2» E C K (by bk)
  have h273 : RR K D E := «lemma:8.2» E D K (by bk)
  have h274 : EA K C E K D E := «lemma:Euclid4» K C E K D E h272 h273
  have h276 : (EE K C K D) ∧ (EE E C E D) ∧ (EA K E C K E D) := «proposition:26B» E K C E K D h263 h266 h271 h274 (by bk)
  have h281 : RA E K z := «lemma:ray4» E z K (Or.inl (show BE E z K by bk)) (by bk)
  have h286 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h287 : EA C E K C E z := «lemma:equalangleshelper» C E K C E K C z (by bk) h286 h281
  have h292 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h293 : EA K E D z E D := «lemma:equalangleshelper» K E D K E D z D (by bk) h281 h292
  have h294 : AS C E K K E D C E D := ⟨z, h287, h293, (show BE C z D by bk)⟩
  obtain ⟨r, h296⟩ := «lemma:extension» K C K C (by bk) (by bk)
  have h298 : AS C E K E K C E C r := «proposition:32» E K C r h263 (by bk)
  have h299 : CO K C r := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K C r by bk)))))
  have h302 : RR r C E := «lemma:collinearright» K C E r h272 h299 (by bk)
  have h303 : RR E C r := «lemma:8.2» r C E h302
  have h304 : EA C E D E C r := «lemma:Euclid4» C E D E C r h37 h303
  have h305 : AS C E K K E D E C r := «lemma:anglesumcongruence» C E K K E D C E D E C r h294 h304
  have h306 : EA E K C K E D := «lemma:anglesubtraction» C E K E K C E C r K E D h298 h305
  have h308 : EA C E K K E D := «lemma:equalanglestransitive» C E K K E C K E D (by bk) (by bk)
  have h310 : EA E K C C E K := «lemma:equalanglestransitive» E K C K E D C E K h306 (by bk)
  have h312 : EA C E K C K E := «lemma:equalanglestransitive» C E K E K C C K E (by bk) (by bk)
  have h313 : TR C E K := (show NC C E K by bk)
  have h314 : EE C E C K := «proposition:06» C E K h313 h312
  have h318 : RA K E z := «lemma:ray4» K z E (Or.inl (show BE K z E by bk)) (by bk)
  have h322 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h323 : EA C K E C K z := «lemma:equalangleshelper» C K E C K E C z (by bk) h322 h318
  have h327 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h328 : EA E K D z K D := «lemma:equalangleshelper» E K D E K D z D (by bk) h318 h327
  have h329 : AS C K E E K D C K D := ⟨z, h323, h328, (show BE C z D by bk)⟩
  have h330 : EA K E D C K E := «lemma:equalanglestransitive» K E D C E K C K E (by bk) h312
  have h331 : EA K E D D K E := «lemma:equalanglestransitive» K E D C K E D K E h330 (by bk)
  have h332 : EA K E D E K D := «lemma:equalanglestransitive» K E D D K E E K D h331 (by bk)
  have h333 : EA C E D C K D := «lemma:angleaddition» C E K K E D C E D C K E E K D C K D h294 h312 h332 h329
  have h335 : RR C K D := «lemma:equaltorightisright» C E D C K D h37 (by bk)
  have h338 : RA C D z := «lemma:ray4» C z D (Or.inl (show BE C z D by bk)) (by bk)
  have h339 : CO E C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h341 : SS D D E C := «lemma:samesidereflexive» E C D (by bk)
  have h342 : SS D z E C := «lemma:sameside2» D D E C C z h341 h339 h338
  have h343 : CO E E C := Or.inl (show E = E by bk)
  have h346 : RA E z K := «lemma:ray4» E K z (Or.inr (Or.inr ((show BE E z K by bk)))) (by bk)
  have h347 : SS D K E C := «lemma:sameside2» D z E C E K h342 h343 h346
  have h351 : RA D C z := «lemma:ray4» D z C (Or.inl (show BE D z C by bk)) (by bk)
  have h352 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h354 : SS C C E D := «lemma:samesidereflexive» E D C (by bk)
  have h355 : SS C z E D := «lemma:sameside2» C C E D D z h354 h352 h351
  have h356 : CO E E D := Or.inl (show E = E by bk)
  have h357 : SS C K E D := «lemma:sameside2» C z E D E K h355 h356 h346
  obtain ⟨F, w, h358⟩ := «lemma:IV.3A» J E P Q D A h1 (by bk) h2 h44
  have h365 : NC E D F := «lemma:rightangleNC» E D F (by bk)
  have h367 : TR E F D := (show NC E F D by bk)
  have h368 : NC E A F := «lemma:rightangleNC» E A F (by bk)
  have h370 : TR E F A := (show NC E F A by bk)
  have h372 : EA E F D A F E := «lemma:equalanglestransitive» E F D D F E A F E (by bk) (by bk)
  have h375 : EA E F D E F A := «lemma:equalanglestransitive» E F D A F E E F A h372 (by bk)
  have h376 : RR F D E := «lemma:8.2» E D F (by bk)
  have h377 : RR F A E := «lemma:8.2» E A F (by bk)
  have h378 : EA F D E F A E := «lemma:Euclid4» F D E F A E h376 h377
  have h380 : (EE F D F A) ∧ (EE E D E A) ∧ (EA F E D F E A) := «proposition:26B» E F D E F A h367 h370 h375 h378 (by bk)
  have h385 : RA E F w := «lemma:ray4» E w F (Or.inl (show BE E w F by bk)) (by bk)
  have h390 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h391 : EA D E F D E w := «lemma:equalangleshelper» D E F D E F D w (by bk) h390 h385
  have h396 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) h3
  have h397 : EA F E A w E A := «lemma:equalangleshelper» F E A F E A w A (by bk) h385 h396
  have h398 : AS D E F F E A D E A := ⟨w, h391, h397, (show BE D w A by bk)⟩
  have h399 : NE F D := («lemma:NCdistinct» E F D (by bk)).2.1
  obtain ⟨s, h400⟩ := «lemma:extension» F D F D h399 h399
  have h402 : AS D E F E F D E D s := «proposition:32» E F D s h367 (by bk)
  have h403 : CO F D s := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F D s by bk)))))
  have h406 : RR s D E := «lemma:collinearright» F D E s h376 h403 (by bk)
  have h407 : RR E D s := «lemma:8.2» s D E h406
  have h408 : EA D E A E D s := «lemma:Euclid4» D E A E D s h38 h407
  have h409 : AS D E F F E A E D s := «lemma:anglesumcongruence» D E F F E A D E A E D s h398 h408
  have h410 : EA E F D F E A := «lemma:anglesubtraction» D E F E F D E D s F E A h402 h409
  have h412 : EA D E F F E A := «lemma:equalanglestransitive» D E F F E D F E A (by bk) (by bk)
  have h414 : EA E F D D E F := «lemma:equalanglestransitive» E F D F E A D E F h410 (by bk)
  have h416 : EA D E F D F E := «lemma:equalanglestransitive» D E F E F D D F E (by bk) (by bk)
  have h417 : TR D E F := (show NC D E F by bk)
  have h418 : EE D E D F := «proposition:06» D E F h417 h416
  have h422 : RA F E w := «lemma:ray4» F w E (Or.inl (show BE F w E by bk)) (by bk)
  have h426 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl (show D = D by bk))) h399
  have h427 : EA D F E D F w := «lemma:equalangleshelper» D F E D F E D w (by bk) h426 h422
  have h429 : NE F A := («lemma:NCdistinct» E F A (by bk)).2.1
  have h431 : RA F A A := «lemma:ray4» F A A (Or.inr (Or.inl (show A = A by bk))) h429
  have h432 : EA E F A w F A := «lemma:equalangleshelper» E F A E F A w A (by bk) h422 h431
  have h433 : AS D F E E F A D F A := ⟨w, h427, h432, (show BE D w A by bk)⟩
  have h434 : EA F E A D F E := «lemma:equalanglestransitive» F E A D E F D F E (by bk) h416
  have h435 : EA F E A A F E := «lemma:equalanglestransitive» F E A D F E A F E h434 (by bk)
  have h436 : EA F E A E F A := «lemma:equalanglestransitive» F E A A F E E F A h435 (by bk)
  have h437 : EA D E A D F A := «lemma:angleaddition» D E F F E A D E A D F E E F A D F A h398 h416 h436 h433
  have h439 : RR D F A := «lemma:equaltorightisright» D E A D F A h38 (by bk)
  have h442 : RA D A w := «lemma:ray4» D w A (Or.inl (show BE D w A by bk)) (by bk)
  have h443 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h445 : SS A A E D := «lemma:samesidereflexive» E D A (by bk)
  have h446 : SS A w E D := «lemma:sameside2» A A E D D w h445 h443 h442
  have h447 : CO E E D := Or.inl (show E = E by bk)
  have h450 : RA E w F := «lemma:ray4» E F w (Or.inr (Or.inr ((show BE E w F by bk)))) (by bk)
  have h451 : SS A F E D := «lemma:sameside2» A w E D E F h446 h447 h450
  have h455 : RA A D w := «lemma:ray4» A w D (Or.inl (show BE A w D by bk)) (by bk)
  have h456 : CO E A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h458 : SS D D E A := «lemma:samesidereflexive» E A D (by bk)
  have h459 : SS D w E A := «lemma:sameside2» D D E A A w h458 h456 h455
  have h460 : CO E E A := Or.inl (show E = E by bk)
  have h461 : SS D F E A := «lemma:sameside2» D w E A E F h459 h460 h450
  have h462 : CO E A E := Or.inr (Or.inl (show E = E by bk))
  have h463 : OS B E A D := ⟨E, (show BE B E D by bk), h462, (show NC E A B by bk)⟩
  have h465 : OS G E A D := «lemma:planeseparation» G B E A D (by bk) h463
  have h466 : OS D E A G := «lemma:oppositesidesymmetric» G E A D h465
  have h468 : OS F E A G := «lemma:planeseparation» F D E A G (by bk) h466
  have h469 : OS G E A F := «lemma:oppositesidesymmetric» F E A G h468
  have h470 : CO A G F := «lemma:erectedperpendicularunique3» E A G F (by bk) (by bk)
  obtain ⟨c, h471⟩ := id h469
  have h474 : CO G c F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G c F by bk)))))
  have h479 : CO G F G := Or.inr (Or.inl (show G = G by bk))
  have h486 : c = A := by
    have hf : (NE c A) → False := by
      intro h480
      have h481 : CO c A G := «lemma:collinear5» G F c A G (by bk) (by bk) (by bk) h479
      have h483 : CO A G E := «lemma:collinear4» c A G E h481 (by bk) h480
      exact nc_co_false (show NC E A G by bk) (show CO E A G by bk)
    exact Classical.byContradiction hf
  have h487 : BE G A F := by have hr := (show BE G c F by bk); subst h486; exact hr
  have h488 : CO E B E := Or.inr (Or.inl (show E = E by bk))
  have h489 : OS A E B C := ⟨E, (show BE A E C by bk), h488, (show NC E B A by bk)⟩
  have h491 : OS G E B C := «lemma:planeseparation» G A E B C (by bk) h489
  have h492 : OS C E B G := «lemma:oppositesidesymmetric» G E B C h491
  have h494 : OS H E B G := «lemma:planeseparation» H C E B G (by bk) h492
  have h495 : OS G E B H := «lemma:oppositesidesymmetric» H E B G h494
  have h496 : CO B G H := «lemma:erectedperpendicularunique3» E B G H (by bk) (by bk)
  obtain ⟨d, h497⟩ := id h495
  have h500 : CO G d H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G d H by bk)))))
  have h505 : CO G H G := Or.inr (Or.inl (show G = G by bk))
  have h512 : d = B := by
    have hf : (NE d B) → False := by
      intro h506
      have h507 : CO d B G := «lemma:collinear5» G H d B G (by bk) (by bk) (by bk) h505
      have h509 : CO B G E := «lemma:collinear4» d B G E h507 (by bk) h506
      exact nc_co_false (show NC E B G by bk) (show CO E B G by bk)
    exact Classical.byContradiction hf
  have h513 : BE G B H := by have hr := (show BE G d H by bk); subst h512; exact hr
  have h514 : CO E C E := Or.inr (Or.inl (show E = E by bk))
  have h515 : OS B E C D := ⟨E, (show BE B E D by bk), h514, (show NC E C B by bk)⟩
  have h517 : OS H E C D := «lemma:planeseparation» H B E C D (by bk) h515
  have h518 : OS D E C H := «lemma:oppositesidesymmetric» H E C D h517
  have h520 : OS K E C H := «lemma:planeseparation» K D E C H (by bk) h518
  have h521 : OS H E C K := «lemma:oppositesidesymmetric» K E C H h520
  have h522 : CO C H K := «lemma:erectedperpendicularunique3» E C H K (by bk) (by bk)
  obtain ⟨e, h523⟩ := id h521
  have h526 : CO H e K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H e K by bk)))))
  have h531 : CO H K H := Or.inr (Or.inl (show H = H by bk))
  have h538 : e = C := by
    have hf : (NE e C) → False := by
      intro h532
      have h533 : CO e C H := «lemma:collinear5» H K e C H (by bk) (by bk) (by bk) h531
      have h535 : CO C H E := «lemma:collinear4» e C H E h533 (by bk) h532
      exact nc_co_false (show NC E C H by bk) (show CO E C H by bk)
    exact Classical.byContradiction hf
  have h539 : BE H C K := by have hr := (show BE H e K by bk); subst h538; exact hr
  have h540 : CO E D E := Or.inr (Or.inl (show E = E by bk))
  have h541 : OS C E D A := ⟨E, (show BE C E A by bk), h540, (show NC E D C by bk)⟩
  have h543 : OS K E D A := «lemma:planeseparation» K C E D A (by bk) h541
  have h544 : OS A E D K := «lemma:oppositesidesymmetric» K E D A h543
  have h546 : OS F E D K := «lemma:planeseparation» F A E D K (by bk) h544
  have h547 : OS K E D F := «lemma:oppositesidesymmetric» F E D K h546
  have h548 : CO D K F := «lemma:erectedperpendicularunique3» E D K F (by bk) (by bk)
  obtain ⟨f, h549⟩ := id h547
  have h552 : CO K f F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K f F by bk)))))
  have h557 : CO K F K := Or.inr (Or.inl (show K = K by bk))
  have h564 : f = D := by
    have hf : (NE f D) → False := by
      intro h558
      have h559 : CO f D K := «lemma:collinear5» K F f D K (by bk) (by bk) (by bk) h557
      have h561 : CO D K E := «lemma:collinear4» f D K E h559 (by bk) h558
      exact nc_co_false (show NC E D K by bk) (show CO E D K by bk)
    exact Classical.byContradiction hf
  have h565 : BE K D F := by have hr := (show BE K f F by bk); subst h564; exact hr
  have h571 : EE G B E A := «lemma:congruencetransitive» G B A G E A (by bk) (by bk)
  have h574 : EE E B E A := «lemma:radiiequal» J E P Q B A h1 (by bk) h2
  have h575 : EE B H E A := «lemma:congruencetransitive» B H E B E A (by bk) h574
  have h578 : EE H C E A := «lemma:congruencetransitive» H C B H E A (by bk) h575
  have h581 : EE E C E A := «lemma:radiiequal» J E P Q C A h1 (by bk) h2
  have h582 : EE C K E A := «lemma:congruencetransitive» C K E C E A (by bk) h581
  have h585 : EE K D E A := «lemma:congruencetransitive» K D C K E A (by bk) h582
  have h588 : EE E D E A := «lemma:radiiequal» J E P Q D A h1 (by bk) h2
  have h589 : EE D F E A := «lemma:congruencetransitive» D F E D E A (by bk) h588
  have h592 : EE F A E A := «lemma:congruencetransitive» F A D F E A (by bk) h589
  have h594 : EE F A G B := «lemma:congruencetransitive» F A E A G B h592 (by bk)
  have h596 : EE A G B H := «lemma:congruencetransitive» A G E A B H (by bk) (by bk)
  have h597 : EE F G G H := «cn:sumofparts» F A G B G H h594 h596 (by bk) h513
  have h599 : EE F A H C := «lemma:congruencetransitive» F A E A H C h592 (by bk)
  have h601 : EE A G C K := «lemma:congruencetransitive» A G E A C K (by bk) (by bk)
  have h602 : EE F G H K := «cn:sumofparts» F A H C G K h599 h601 (by bk) h539
  have h604 : EE F A K D := «lemma:congruencetransitive» F A E A K D h592 (by bk)
  have h606 : EE A G D F := «lemma:congruencetransitive» A G E A D F (by bk) (by bk)
  have h607 : EE F G K F := «cn:sumofparts» F A K D G F h604 h606 (by bk) h565
  have h610 : RA G B H := «lemma:ray4» G H B (Or.inr (Or.inr (h513))) (by bk)
  have h611 : RR A G H := «lemma:8.3» A G B H h127 h610
  have h612 : RR H G A := «lemma:8.2» A G H h611
  have h614 : RA G A F := «lemma:ray4» G F A (Or.inr (Or.inr ((show BE G A F by bk)))) (by bk)
  have h615 : RR H G F := «lemma:8.3» H G A F h612 h614
  have h616 : RR F G H := «lemma:8.2» H G F h615
  have h619 : RA H C K := «lemma:ray4» H K C (Or.inr (Or.inr (h539))) (by bk)
  have h620 : RR B H K := «lemma:8.3» B H C K h231 h619
  have h621 : RR K H B := «lemma:8.2» B H K h620
  have h623 : RA H B G := «lemma:ray4» H G B (Or.inr (Or.inr ((show BE H B G by bk)))) (by bk)
  have h624 : RR K H G := «lemma:8.3» K H B G h621 h623
  have h625 : RR G H K := «lemma:8.2» K H G h624
  have h628 : RA K D F := «lemma:ray4» K F D (Or.inr (Or.inr (h565))) (by bk)
  have h629 : RR C K F := «lemma:8.3» C K D F h335 h628
  have h630 : RR F K C := «lemma:8.2» C K F h629
  have h632 : RA K C H := «lemma:ray4» K H C (Or.inr (Or.inr ((show BE K C H by bk)))) (by bk)
  have h633 : RR F K H := «lemma:8.3» F K C H h630 h632
  have h634 : RR H K F := «lemma:8.2» F K H h633
  have h637 : RA F A G := «lemma:ray4» F G A (Or.inr (Or.inr ((show BE F A G by bk)))) h429
  have h638 : RR D F G := «lemma:8.3» D F A G h439 h637
  have h639 : RR G F D := «lemma:8.2» D F G h638
  have h641 : RA F D K := «lemma:ray4» F K D (Or.inr (Or.inr ((show BE F D K by bk)))) h399
  have h642 : RR G F K := «lemma:8.3» G F D K h639 h641
  have h643 : RR K F G := «lemma:8.2» G F K h642
  have h644 : SQ F G H K := ⟨h602, h597, h607, h643, h616, h625, h634⟩
  have h645 : RR F A E := «lemma:8.2» E A F (by bk)
  have h646 : TA F G J A := «lemma:III.16C» J E P Q A F G h1 h2 (by bk) h645
  have h647 : RR G B E := «lemma:8.2» E B G (by bk)
  have h648 : TA G H J B := «lemma:III.16C» J E P Q B G H h1 (by bk) h513 h647
  have h649 : RR H C E := «lemma:8.2» E C H (by bk)
  have h650 : TA H K J C := «lemma:III.16C» J E P Q C H K h1 (by bk) h539 h649
  have h651 : RR K D E := «lemma:8.2» E D K (by bk)
  have h652 : TA K F J D := «lemma:III.16C» J E P Q D K F h1 (by bk) h565 h651
  exact ⟨B, C, D, F, G, H, K, (show (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (TA F G J A) ∧ (TA G H J B) ∧ (TA H K J C) ∧ (TA K F J D) ∧ (BE F A G) ∧ (BE G B H) ∧ (BE H C K) ∧ (BE K D F) ∧ (SQ F G H K) by bk)⟩

end Euclid
