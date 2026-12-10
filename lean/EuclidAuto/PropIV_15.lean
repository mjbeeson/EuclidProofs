import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_9_5
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angledistinct
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear5
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_righttogether
import EuclidAuto.L_supplements
import EuclidAuto.Prop01
import EuclidAuto.Prop04
import EuclidAuto.Prop08
import EuclidAuto.Prop10
import EuclidAuto.Prop15
import EuclidAuto.Prop23B
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.15» (J G P Q A : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) :
    ∃ B C D E F, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (ON F J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E F) ∧ (EE E F F A) ∧ (EA F A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E F) ∧ (EA D E F E F A) ∧ (BE A G D) ∧ (BE B G E) ∧ (BE C G F) := by
  have h3 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h5 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G A P Q h3 h5
  obtain ⟨D, h7⟩ := «lemma:extension» A G G A (by bk) h3
  obtain ⟨C, h11⟩ := «proposition:01» G D (by bk)
  have h14 : (EE G D D C) ∧ (EE D C C G) := (show EL G D C by bk)
  have h17 : NC G D C := (show TR G D C by bk)
  obtain ⟨L, K, h23⟩ := «proposition:23B» G D D G C C (by bk) (by bk) h17
  have h27 : NE L G := («lemma:angledistinct» L G K D G C (by bk)).1
  obtain ⟨E, h29⟩ := «lemma:layoff» G L G C (by bk) (by bk)
  have h32 : RA G K D := «lemma:ray5» G D K (by bk)
  have h34 : EA D G C E G D := «lemma:equalangleshelper» D G C L G K E D (by bk) (by bk) h32
  have h36 : RA G E L := «lemma:ray5» G L E (by bk)
  have h38 : CO G D G := Or.inr (Or.inl (show G = G by bk))
  have h39 : OS E G D C := «lemma:9.5» L G D C G E (by bk) h36 h38
  have h40 : NC E G D := «lemma:equalanglesNC» D G C E G D h34
  have h44 : EA E G D C G D := «lemma:equalanglestransitive» E G D D G C C G D (by bk) (by bk)
  have h46 : (EE E D C D) ∧ (EA G E D G C D) ∧ (EA G D E G D C) := «proposition:04» G E G C D D (by bk) (by bk) h44
  obtain ⟨M, h48⟩ := «proposition:10» G D (by bk)
  have h54 : CO G M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G M D by bk)))))
  have h57 : NC G M C := «lemma:NChelper» G D C G M h17 h38 (by bk) (by bk)
  have h59 : RR G M C := ⟨D, (show BE G M D by bk), (show EE G M D M by bk), (show EE G C D C by bk), (show NE M C by bk)⟩
  have h60 : EE G E D C := «lemma:congruencetransitive» G E G C D C (by bk) (by bk)
  have h63 : EE G E D E := «lemma:congruencetransitive» G E D C D E h60 (by bk)
  have h64 : NC G M E := «lemma:NChelper» G D E G M (by bk) h38 (by bk) (by bk)
  have h66 : RR G M E := ⟨D, (show BE G M D by bk), (show EE G M D M by bk), h63, (show NE M E by bk)⟩
  have h67 : RR C M G := «lemma:8.2» G M C h59
  have h68 : OS C G D E := «lemma:oppositesidesymmetric» E G D C h39
  obtain ⟨R, h69⟩ := id h68
  have h72 : CO G M R := «lemma:collinear5» G D G M R (by bk) h38 (by bk) (by bk)
  have h73 : OS C G M E := ⟨R, (show BE C R E by bk), h72, h57⟩
  have h74 : (RT C M G G M E) ∧ (BE C M E) := «lemma:righttogether» C M G E h67 h66 h73
  have h81 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h83 : RA G D M := «lemma:ray4» G M D (Or.inl (show BE G M D by bk)) (by bk)
  have h84 : EA E G D E G M := «lemma:equalangleshelper» E G D E G D E M (by bk) h81 h83
  have h88 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h89 : EA D G C M G C := «lemma:equalangleshelper» D G C D G C M C (by bk) h83 h88
  have h91 : AS E G D D G C E G C := ⟨M, h84, h89, (show BE E M C by bk)⟩
  have h92 : TR C D G := (show NC C D G by bk)
  have h94 : AS G C D C D G C G A := «proposition:32» C D G A h92 (by bk)
  have h98 : EE G C D G := «lemma:congruencetransitive» G C D C D G (by bk) (by bk)
  have h100 : TR D C G := (show NC D C G by bk)
  have h101 : (EA D G C C D G) ∧ (EA C D G G C D) ∧ (EA G C D D G C) := «proposition:08» G D C D C G (by bk) h100 (by bk) h98 (by bk)
  have h105 : EA G C D E G D := «lemma:equalanglestransitive» G C D D G C E G D (by bk) h34
  have h107 : EA C G A E G C := «lemma:angleaddition» G C D C D G C G A E G D D G C E G C h94 h105 (by bk) h91
  have h108 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G D by bk)))))
  have h110 : NC G A C := «lemma:NChelper» G D C G A h17 h38 (by bk) h3
  have h114 : EA E G C A G C := «lemma:equalanglestransitive» E G C C G A A G C (by bk) (by bk)
  obtain ⟨F, h116⟩ := «lemma:extension» C G G C (by bk) (by bk)
  obtain ⟨B, h120⟩ := «lemma:extension» E G G E (by bk) (by bk)
  have h123 : SU E G C C B := ⟨h88, (show BE E G B by bk)⟩
  have h124 : SU A G C C D := ⟨h88, (show BE A G D by bk)⟩
  have h125 : EA C G B C G D := «lemma:supplements» E G C A G C C B C D h114 h123 h124
  have h126 : EE G C G D := «lemma:congruencetransitive» G C D C G D (by bk) (by bk)
  have h127 : EE G C G A := «lemma:congruencetransitive» G C G D G A h126 (by bk)
  have h128 : EE G E G A := «lemma:congruencetransitive» G E G C G A (by bk) h127
  have h129 : EE G B G A := «lemma:congruencetransitive» G B G E G A (by bk) h128
  have h130 : EE G F G A := «lemma:congruencetransitive» G F G C G A (by bk) h127
  have h134 : CO E G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E G B by bk)))))
  have h137 : CO C G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G F by bk)))))
  have h139 : CO G E G := Or.inr (Or.inl (show G = G by bk))
  have h140 : CO G B G := Or.inr (Or.inl (show G = G by bk))
  have h141 : CO G C G := Or.inr (Or.inl (show G = G by bk))
  have h144 : NC G B D := «lemma:NChelper» G E D G B (by bk) h139 (by bk) (by bk)
  have h146 : NC G A B := «lemma:NChelper» G D B G A (by bk) h38 (by bk) h3
  have h148 : EA D G E D G C := «lemma:equalanglesflip» E G D C G D h44
  have h149 : EA D G E C G D := «lemma:equalanglestransitive» D G E D G C C G D h148 (by bk)
  have h150 : (EA A G B E G D) ∧ (EA B G D A G E) := «proposition:15» A G D B E (by bk) (by bk) (by bk)
  have h152 : EA A G B C G D := «lemma:equalanglestransitive» A G B E G D C G D (by bk) h44
  have h153 : NC G F D := «lemma:NChelper» G C D G F (by bk) h141 (by bk) (by bk)
  have h155 : NC G A F := «lemma:NChelper» G D F G A (by bk) h38 (by bk) h3
  have h157 : (EA A G F C G D) ∧ (EA F G D A G C) := «proposition:15» A G D F C (by bk) (by bk) (by bk)
  have h159 : EA F G A D G C := «lemma:equalanglesflip» A G F C G D (by bk)
  have h160 : EA F G A C G D := «lemma:equalanglestransitive» F G A D G C C G D h159 (by bk)
  have h161 : EA B G C D G C := «lemma:equalanglesflip» C G B C G D h125
  have h162 : EA B G C C G D := «lemma:equalanglestransitive» B G C D G C C G D h161 (by bk)
  have h164 : NC C G B := «lemma:equalanglesNC» C G D C G B (by bk)
  have h166 : NC G E C := «lemma:NChelper» G B C G E (by bk) h140 (by bk) (by bk)
  have h168 : NC G F E := «lemma:NChelper» G C E G F (by bk) h141 (by bk) (by bk)
  have h170 : (EA E G F C G B) ∧ (EA F G B E G C) := «proposition:15» E G B F C (by bk) (by bk) (by bk)
  have h172 : EA E G F C G D := «lemma:equalanglestransitive» E G F C G B C G D (by bk) h125
  have h174 : EE G B P Q := «lemma:congruencetransitive» G B G A P Q h129 h5
  have h175 : ON B J := ⟨P, Q, G, h1, h174, h6⟩
  have h176 : EE G C P Q := «lemma:congruencetransitive» G C G A P Q h127 h5
  have h177 : ON C J := ⟨P, Q, G, h1, h176, h6⟩
  have h178 : EE G D P Q := «lemma:congruencetransitive» G D G A P Q (by bk) h5
  have h179 : ON D J := ⟨P, Q, G, h1, h178, h6⟩
  have h180 : EE G E P Q := «lemma:congruencetransitive» G E G A P Q h128 h5
  have h181 : ON E J := ⟨P, Q, G, h1, h180, h6⟩
  have h182 : EE G F P Q := «lemma:congruencetransitive» G F G A P Q h130 h5
  have h183 : ON F J := ⟨P, Q, G, h1, h182, h6⟩
  have h189 : EE G B G C := «lemma:congruencetransitive» G B G A G C h129 (by bk)
  have h190 : EE G B G D := «lemma:congruencetransitive» G B G C G D h189 h126
  have h191 : EE G B G E := «lemma:congruencetransitive» G B G A G E h129 (by bk)
  have h192 : EE G B G F := «lemma:congruencetransitive» G B G A G F h129 (by bk)
  have h193 : EE G C G B := «lemma:congruencetransitive» G C G A G B h127 (by bk)
  have h194 : EE G C G D := «lemma:congruencetransitive» G C G B G D h193 h190
  have h195 : EE G C G E := «lemma:congruencetransitive» G C G B G E h193 h191
  have h196 : EE G C G F := «lemma:congruencetransitive» G C G B G F h193 h192
  have h197 : EE G D G B := «lemma:congruencetransitive» G D G A G B (by bk) (by bk)
  have h198 : EE G D G C := «lemma:congruencetransitive» G D G B G C h197 h189
  have h199 : EE G D G E := «lemma:congruencetransitive» G D G C G E h198 h195
  have h200 : EE G D G F := «lemma:congruencetransitive» G D G C G F h198 h196
  have h201 : EE G E G B := «lemma:congruencetransitive» G E G A G B h128 (by bk)
  have h202 : EE G E G C := «lemma:congruencetransitive» G E G B G C h201 h189
  have h203 : EE G E G D := «lemma:congruencetransitive» G E G C G D h202 h194
  have h204 : EE G E G F := «lemma:congruencetransitive» G E G D G F h203 h200
  have h205 : EE G F G B := «lemma:congruencetransitive» G F G A G B h130 (by bk)
  have h206 : EE G F G C := «lemma:congruencetransitive» G F G B G C h205 h189
  have h207 : EE G F G D := «lemma:congruencetransitive» G F G C G D h206 h194
  have h208 : EE G F G E := «lemma:congruencetransitive» G F G D G E h207 h199
  have h211 : NC A G B := «lemma:equalanglesNC» C G D A G B (by bk)
  have h212 : (EE A B C D) ∧ (EA G A B G C D) ∧ (EA G B A G D C) := «proposition:04» G A G C B D (by bk) h190 h152
  have h215 : NC B G C := «lemma:equalanglesNC» C G D B G C (by bk)
  have h216 : (EE B C C D) ∧ (EA G B C G C D) ∧ (EA G C B G D C) := «proposition:04» G B G C C D h189 h194 h162
  have h218 : NC C G D := «lemma:equalanglesNC» C G D C G D (by bk)
  have h219 : (EE C D C D) ∧ (EA G C D G C D) ∧ (EA G D C G D C) := «proposition:04» G C G C D D (by bk) (by bk) (by bk)
  have h222 : NC D G E := «lemma:equalanglesNC» C G D D G E (by bk)
  have h223 : (EE D E C D) ∧ (EA G D E G C D) ∧ (EA G E D G D C) := «proposition:04» G D G C E D h198 h203 h149
  have h226 : NC E G F := «lemma:equalanglesNC» C G D E G F (by bk)
  have h227 : (EE E F C D) ∧ (EA G E F G C D) ∧ (EA G F E G D C) := «proposition:04» G E G C F D h202 h207 h172
  have h230 : NC F G A := «lemma:equalanglesNC» C G D F G A (by bk)
  have h231 : (EE F A C D) ∧ (EA G F A G C D) ∧ (EA G A F G D C) := «proposition:04» G F G C A D h206 (by bk) h160
  have h234 : EE A B B C := «lemma:congruencetransitive» A B C D B C (by bk) (by bk)
  have h236 : EE B C C D := «lemma:congruencetransitive» B C C D C D (by bk) (by bk)
  have h238 : EE C D D E := «lemma:congruencetransitive» C D C D D E (by bk) (by bk)
  have h240 : EE D E E F := «lemma:congruencetransitive» D E C D E F (by bk) (by bk)
  have h242 : EE E F F A := «lemma:congruencetransitive» E F C D F A (by bk) (by bk)
  have h244 : EE F A A B := «lemma:congruencetransitive» F A C D A B (by bk) (by bk)
  have h247 : EA C G B D G C := «lemma:equalanglesflip» B G C C G D h162
  have h249 : EA F G A D G C := «lemma:equalanglestransitive» F G A C G D D G C (by bk) (by bk)
  have h250 : EA F G A C G B := «lemma:equalanglestransitive» F G A D G C C G B h249 (by bk)
  have h256 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h258 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h261 : SU F G A A C := ⟨h256, (show BE F G C by bk)⟩
  have h262 : SU C G B B F := ⟨h258, (show BE C G F by bk)⟩
  have h263 : EA A G C B G F := «lemma:supplements» F G A C G B A C B F h250 h261 h262
  have h264 : (EE A C B F) ∧ (EA G A C G B F) ∧ (EA G C A G F B) := «proposition:04» G A G B C F (by bk) h196 h263
  have h271 : CO F G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F G C by bk)))))
  have h273 : CO G C G := Or.inr (Or.inl (show G = G by bk))
  have h275 : CO G F G := Or.inr (Or.inl (show G = G by bk))
  have h279 : NC G F B := «lemma:NChelper» G C B G F (by bk) h273 (by bk) (by bk)
  have h281 : NC G C A := «lemma:NChelper» G F A G C (by bk) h275 (by bk) (by bk)
  have h282 : NE F B := («lemma:NCdistinct» G F B h279).2.1
  have h285 : NE A B := («lemma:NCdistinct» G A B h146).2.1
  have h294 : NC A F B := «lemma:circleNC» G A F B (by bk) (by bk) (by bk) (by bk) h285 h282
  have h295 : NC B A C := «lemma:circleNC» G B A C (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h296 : TR A F B := h294
  have h297 : TR B A C := h295
  have h298 : (EA F A B A B C) ∧ (EA B F A C A B) ∧ (EA A B F B C A) := «proposition:08» A F B B A C h296 h297 (by bk) (by bk) (by bk)
  have h302 : EA D G C D G C := «lemma:equalanglesflip» C G D C G D (by bk)
  have h304 : EA A G B D G C := «lemma:equalanglestransitive» A G B C G D D G C (by bk) (by bk)
  have h305 : EA A G B D G C := «lemma:equalanglestransitive» A G B D G C D G C h304 (by bk)
  have h311 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h313 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h316 : SU A G B B D := ⟨h311, (show BE A G D by bk)⟩
  have h317 : SU D G C C A := ⟨h313, (show BE D G A by bk)⟩
  have h318 : EA B G D C G A := «lemma:supplements» A G B D G C B D C A h305 h316 h317
  have h319 : (EE B D C A) ∧ (EA G B D G C A) ∧ (EA G D B G A C) := «proposition:04» G B G C D A (by bk) (by bk) h318
  have h326 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G D by bk)))))
  have h328 : CO G D G := Or.inr (Or.inl (show G = G by bk))
  have h330 : CO G A G := Or.inr (Or.inl (show G = G by bk))
  have h334 : NC G A C := «lemma:NChelper» G D C G A (by bk) h328 (by bk) (by bk)
  have h336 : NC G D B := «lemma:NChelper» G A B G D (by bk) h330 (by bk) (by bk)
  have h340 : NE B C := («lemma:NCdistinct» G B C (by bk)).2.1
  have h342 : NE C B := «lemma:inequalitysymmetric» B C h340
  have h349 : NC B A C := «lemma:circleNC» G B A C (by bk) (by bk) (by bk) (by bk) h340 (by bk)
  have h350 : NC C B D := «lemma:circleNC» G C B D (by bk) (by bk) (by bk) h342 (by bk) (by bk)
  have h351 : TR B A C := h349
  have h352 : TR C B D := h350
  have h353 : (EA A B C B C D) ∧ (EA C A B D B C) ∧ (EA B C A C D B) := «proposition:08» B A C C B D h351 h352 (by bk) (by bk) (by bk)
  have h357 : EA E G D D G C := «lemma:equalanglesflip» D G E C G D h149
  have h359 : EA B G C D G C := «lemma:equalanglestransitive» B G C C G D D G C (by bk) (by bk)
  have h360 : EA B G C E G D := «lemma:equalanglestransitive» B G C D G C E G D h359 (by bk)
  have h366 : RA G C C := «lemma:ray4» G C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h368 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h371 : SU B G C C E := ⟨h366, (show BE B G E by bk)⟩
  have h372 : SU E G D D B := ⟨h368, (show BE E G B by bk)⟩
  have h373 : EA C G E D G B := «lemma:supplements» B G C E G D C E D B h360 h371 h372
  have h374 : (EE C E D B) ∧ (EA G C E G D B) ∧ (EA G E C G B D) := «proposition:04» G C G D E B (by bk) h201 h373
  have h381 : CO B G E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B G E by bk)))))
  have h383 : CO G E G := Or.inr (Or.inl (show G = G by bk))
  have h385 : CO G B G := Or.inr (Or.inl (show G = G by bk))
  have h389 : NC G B D := «lemma:NChelper» G E D G B (by bk) h383 (by bk) (by bk)
  have h391 : NC G E C := «lemma:NChelper» G B C G E (by bk) h385 (by bk) (by bk)
  have h392 : NE B D := («lemma:NCdistinct» G B D h389).2.1
  have h394 : NE C B := («lemma:NCdistinct» C B D h350).1
  have h396 : NE D E := («lemma:NCdistinct» G D E (by bk)).2.1
  have h404 : NC C B D := «lemma:circleNC» G C B D (by bk) (by bk) (by bk) h394 (by bk) h392
  have h405 : NC D C E := «lemma:circleNC» G D C E (by bk) (by bk) (by bk) (by bk) h396 (by bk)
  have h406 : TR C B D := h404
  have h407 : TR D C E := h405
  have h408 : (EA B C D C D E) ∧ (EA D B C E C D) ∧ (EA C D B D E C) := «proposition:08» C B D D C E h406 h407 (by bk) (by bk) (by bk)
  have h412 : EA F G E D G C := «lemma:equalanglesflip» E G F C G D h172
  have h414 : EA C G D D G C := «lemma:equalanglestransitive» C G D D G C D G C (by bk) (by bk)
  have h415 : EA C G D F G E := «lemma:equalanglestransitive» C G D D G C F G E h414 (by bk)
  have h421 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h423 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h426 : SU C G D D F := ⟨h421, (show BE C G F by bk)⟩
  have h427 : SU F G E E C := ⟨h423, (show BE F G C by bk)⟩
  have h428 : EA D G F E G C := «lemma:supplements» C G D F G E D F E C h415 h426 h427
  have h429 : (EE D F E C) ∧ (EA G D F G E C) ∧ (EA G F D G C E) := «proposition:04» G D G E F C (by bk) h206 h428
  have h436 : CO C G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G F by bk)))))
  have h438 : CO G F G := Or.inr (Or.inl (show G = G by bk))
  have h440 : CO G C G := Or.inr (Or.inl (show G = G by bk))
  have h444 : NC G C E := «lemma:NChelper» G F E G C (by bk) h438 (by bk) (by bk)
  have h446 : NC G F D := «lemma:NChelper» G C D G F (by bk) h440 (by bk) (by bk)
  have h448 : NE D F := («lemma:NCdistinct» G D F (by bk)).2.1
  have h450 : NE D E := («lemma:NCdistinct» G D E (by bk)).2.1
  have h451 : NE E F := («lemma:NCdistinct» E G F h226).2.2.1
  have h452 : NE E D := «lemma:inequalitysymmetric» D E h450
  have h459 : NC D C E := «lemma:circleNC» G D C E (by bk) (by bk) (by bk) (by bk) h450 (by bk)
  have h460 : NC E D F := «lemma:circleNC» G E D F (by bk) (by bk) (by bk) h452 h451 h448
  have h461 : TR D C E := h459
  have h462 : TR E D F := h460
  have h463 : (EA C D E D E F) ∧ (EA E C D F D E) ∧ (EA D E C E F D) := «proposition:08» D C E E D F h461 h462 (by bk) (by bk) (by bk)
  have h467 : EA A G F D G C := «lemma:equalanglesflip» F G A C G D (by bk)
  have h469 : EA D G E D G C := «lemma:equalanglestransitive» D G E C G D D G C (by bk) (by bk)
  have h470 : EA D G E A G F := «lemma:equalanglestransitive» D G E D G C A G F h469 (by bk)
  have h476 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h478 : RA G F F := «lemma:ray4» G F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h481 : SU D G E E A := ⟨h476, (show BE D G A by bk)⟩
  have h482 : SU A G F F D := ⟨h478, (show BE A G D by bk)⟩
  have h483 : EA E G A F G D := «lemma:supplements» D G E A G F E A F D h470 h481 h482
  have h484 : (EE E A F D) ∧ (EA G E A G F D) ∧ (EA G A E G D F) := «proposition:04» G E G F A D (by bk) (by bk) h483
  have h491 : CO D G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D G A by bk)))))
  have h493 : CO G A G := Or.inr (Or.inl (show G = G by bk))
  have h495 : CO G D G := Or.inr (Or.inl (show G = G by bk))
  have h499 : NC G D F := «lemma:NChelper» G A F G D (by bk) h493 (by bk) (by bk)
  have h501 : NC G A E := «lemma:NChelper» G D E G A (by bk) h495 (by bk) (by bk)
  have h502 : NE D F := («lemma:NCdistinct» G D F h499).2.1
  have h503 : NE E A := («lemma:NCdistinct» G A E h501).2.2.2.2.1
  have h504 : NE E D := («lemma:NCdistinct» E D F h460).1
  have h505 : NE E F := («lemma:NCdistinct» E D F h460).2.2.1
  have h506 : NE F A := («lemma:NCdistinct» G F A (by bk)).2.1
  have h507 : NE F E := «lemma:inequalitysymmetric» E F h505
  have h514 : NC E D F := «lemma:circleNC» G E D F (by bk) (by bk) (by bk) h504 h505 h502
  have h515 : NC F E A := «lemma:circleNC» G F E A (by bk) (by bk) (by bk) h507 h506 h503
  have h516 : TR E D F := h514
  have h517 : TR F E A := h515
  have h518 : (EA D E F E F A) ∧ (EA F D E A E F) ∧ (EA E F D F A E) := «proposition:08» E D F F E A h516 h517 (by bk) (by bk) (by bk)
  exact ⟨B, C, D, E, F, (show (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (ON F J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E F) ∧ (EE E F F A) ∧ (EA F A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E F) ∧ (EA D E F E F A) ∧ (BE A G D) ∧ (BE B G E) ∧ (BE C G F) by bk)⟩

end Euclid
