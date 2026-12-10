import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumassociative2
import EuclidAuto.L_anglesumassociative3
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.Prop05
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20B» (E D C B P Q G : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : BE E P C) (h7 : BE B P D) (h8 : BE C Q G) (h9 : BE E Q B) (h10 : BE G E D) :
    DA B E C B D C := by
  have h17 : RA E B Q := «lemma:ray4» E Q B (Or.inl h9) (by bk)
  have h20 : CO E D G := Or.inr (Or.inr (Or.inr (Or.inl (show BE D E G by bk))))
  have h22 : CO E D E := Or.inr (Or.inl (show E = E by bk))
  have h23 : NC G E B := «lemma:NChelper» E D B G E h4 h20 h22 (by bk)
  have h27 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h29 : EA G E B G E Q := «lemma:equalangleshelper» G E B G E B G Q (by bk) h27 h17
  have h32 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h34 : CO E B Q := «lemma:rayimpliescollinear» E B Q h17
  have h35 : CO E B E := Or.inr (Or.inl (show E = E by bk))
  have h36 : NE E Q := «lemma:raystrict» E B Q h17
  have h37 : NC E Q G := «lemma:NChelper» E B G E Q (by bk) h35 h34 h36
  have h39 : CO G Q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G Q C by bk)))))
  have h41 : CO G Q Q := Or.inr (Or.inr (Or.inl (show Q = Q by bk)))
  have h44 : NC C Q E := «lemma:NChelper» G Q E C Q (by bk) h39 h41 (by bk)
  have h46 : CO E Q E := Or.inr (Or.inl (show E = E by bk))
  have h47 : CO E B Q := «lemma:rayimpliescollinear» E B Q h17
  have h49 : NE E B := «lemma:ray2» E B Q h17
  have h50 : NC E B C := «lemma:NChelper» E Q C E B (by bk) h46 (by bk) h49
  have h53 : EA B E C Q E C := «lemma:equalangleshelper» B E C B E C Q C (by bk) h17 h32
  have h54 : AS G E B B E C G E C := ⟨Q, h29, h53, (show BE G Q C by bk)⟩
  have h57 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h61 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h62 : CO G E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h65 : NC G D B := «lemma:NChelper» E D B G D h4 (by bk) h61 (by bk)
  have h68 : RA D G G := «lemma:ray4» D G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
  have h72 : RA D P B := «lemma:ray4» D B P (Or.inr (Or.inr ((show BE D P B by bk)))) (by bk)
  have h73 : RA D B P := «lemma:ray5» D P B h72
  have h74 : RA D G E := «lemma:ray4» D E G (Or.inl (show BE D E G by bk)) (by bk)
  have h76 : EA G D B E D P := «lemma:equalangleshelper» G D B G D B E P (by bk) h74 h73
  have h81 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h82 : EA B D C P D C := «lemma:equalangleshelper» B D C B D C P C (by bk) h73 h81
  have h83 : AS G D B B D C E D C := ⟨P, h76, h82, h6⟩
  have h86 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr ((show BE D E G by bk)))) (by bk)
  have h87 : EA E D C G D C := «lemma:equalangleshelper» E D C E D C G C (by bk) h86 h81
  have h88 : AS G D B B D C G D C := «lemma:angleaddition2» G D B B D C E D C G D C h83 h87
  have h92 : TR B D E := (show NC B D E by bk)
  have h94 : AS E B D B D E B E G := «proposition:32» B D E G h92 (by bk)
  have h95 : TR E D B := h4
  have h97 : IS E D B := ⟨h95, (show EE E D E B by bk)⟩
  have h98 : EA E D B E B D := «proposition:05» E D B h97
  have h101 : EA E B D B D E := «lemma:equalanglestransitive» E B D E D B B D E (by bk) (by bk)
  have h105 : AS E D B E D B B E G := «lemma:anglesumrespectscongruence» E B D B D E B E G E D B E D B h94 (by bk) (by bk)
  have h107 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h108 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr ((show BE D E G by bk)))) (by bk)
  have h110 : EA E D B G D B := «lemma:equalangleshelper» E D B E D B G B (by bk) h108 h107
  have h111 : AS G D B G D B B E G := «lemma:anglesumrespectscongruence» E D B E D B B E G G D B G D B h105 h110 h110
  have h114 : AS G D B G D B G E B := «lemma:angleaddition2» G D B G D B B E G G E B h111 (by bk)
  have h115 : DA G E B G D B := «lemma:sumofequalsisdouble» G D B G D B G E B (by bk) h114
  have h119 : TR C D E := (show NC C D E by bk)
  have h121 : AS E C D C D E C E G := «proposition:32» C D E G h119 (by bk)
  have h122 : TR E D C := (show NC E D C by bk)
  have h124 : IS E D C := ⟨h122, (show EE E D E C by bk)⟩
  have h125 : EA E D C E C D := «proposition:05» E D C h124
  have h128 : EA E C D C D E := «lemma:equalanglestransitive» E C D E D C C D E (by bk) (by bk)
  have h132 : AS E D C E D C C E G := «lemma:anglesumrespectscongruence» E C D C D E C E G E D C E D C h121 (by bk) (by bk)
  have h134 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h135 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr ((show BE D E G by bk)))) (by bk)
  have h137 : EA E D C G D C := «lemma:equalangleshelper» E D C E D C G C (by bk) h135 h134
  have h138 : AS G D C G D C C E G := «lemma:anglesumrespectscongruence» E D C E D C C E G G D C G D C h132 h137 h137
  have h141 : CO D E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h142 : CO D E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D E G by bk)))))
  have h144 : NC G E C := «lemma:NChelper» D E C G E (by bk) h142 h141 (by bk)
  have h147 : AS G D C G D C G E C := «lemma:angleaddition2» G D C G D C C E G G E C h138 (by bk)
  have h148 : NC G D C := «lemma:equalanglesNC» E D C G D C h137
  have h150 : DA G E C G D C := «lemma:sumofequalsisdouble» G D C G D C G E C (by bk) h147
  have h169 : RA D E G := «lemma:ray4» D G E (Or.inr (Or.inr ((show BE D E G by bk)))) (by bk)
  have h171 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h172 : EA E D B G D B := «lemma:equalangleshelper» E D B E D B G B (by bk) h169 h171
  have h175 : RA D P B := «lemma:ray5» D B P h73
  have h178 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h180 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h181 : CO D B P := «lemma:rayimpliescollinear» D B P h73
  have h183 : NE D P := «lemma:ray2» D P B h175
  have h185 : NC P D C := «lemma:NChelper» B D C P D (by bk) (by bk) h180 (by bk)
  have h186 : EA B D C P D C := «lemma:equalangleshelper» B D C B D C P C (by bk) h73 h178
  have h190 : TR E D C := (show NC E D C by bk)
  have h191 : IS E D C := ⟨h190, (show EE E D E C by bk)⟩
  have h192 : EA E D C E C D := «proposition:05» E D C h191
  have h195 : RA C E P := «lemma:ray4» C P E (Or.inl (show BE C P E by bk)) (by bk)
  have h198 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h200 : CO G D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h10)))))
  have h201 : CO G D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h203 : NC E D C := «lemma:NChelper» G D C E D (by bk) h200 h201 (by bk)
  have h205 : CO E C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h206 : CO E C P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h6)))))
  have h208 : NC P C D := «lemma:NChelper» E C D P C (by bk) h206 h205 (by bk)
  have h210 : RA C P E := «lemma:ray5» C E P h195
  have h212 : EA P C D E C D := «lemma:equalangleshelper» P C D P C D E D (by bk) h210 (by bk)
  have h213 : RA D G E := «lemma:ray4» D E G (Or.inl (show BE D E G by bk)) (by bk)
  have h214 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h217 : EA E C D G D C := «lemma:equalangleshelper» E C D E D C G C (by bk) h169 h214
  have h220 : TR D C P := (show NC D C P by bk)
  have h221 : AS P D C D C P D P E := «proposition:32» D C P E h220 (by bk)
  have h222 : EA P D C B D C := «lemma:equalangleshelper» P D C B D C B C (by bk) h171 h214
  have h224 : EA D C P D C E := «lemma:equalangleshelper» D C P D C P D E (by bk) (by bk) h210
  have h225 : IS E D C := ⟨h190, (show EE E D E C by bk)⟩
  have h226 : EA E D C E C D := «proposition:05» E D C h225
  have h227 : EA C D E D C E := «lemma:equalanglesflip» E D C E C D h226
  have h230 : EA C D E C D G := «lemma:equalangleshelper» C D E C D E C G (by bk) h214 h169
  have h233 : EA C D E G D C := «lemma:equalanglestransitive» C D E C D G G D C h230 (by bk)
  have h234 : EA D C E G D C := «lemma:equalanglestransitive» D C E C D E G D C (by bk) h233
  have h237 : EA D C P G D C := «lemma:equalanglestransitive» D C P D C E G D C (by bk) (by bk)
  have h238 : AS B D C G D C D P E := «lemma:anglesumrespectscongruence» P D C D C P D P E B D C G D C h221 h222 h237
  have h240 : AS B D C G D B G D C := («lemma:anglesumcommutative» G D B B D C G D C (by bk)).2
  obtain ⟨U, V, W, h241⟩ := «lemma:anglesumassociative3» B D C G D B G D C B D C D P E h240 h238
  have h242 : AS U V W G D B D P E := «lemma:anglesumassociative2» B D C G D B G D C B D C D P E U V W G D C h240 h238 h241 (by bk)
  have h243 : NC D P E := «lemma:anglesumNC» U V W G D B D P E h242
  have h246 : AS U V W G D B E P D := «lemma:angleaddition2» U V W G D B D P E E P D h242 (by bk)
  have h247 : NC E P D := «lemma:equalanglesNC» D P E E P D (by bk)
  have h249 : CO D P B := «lemma:rayimpliescollinear» D P B h175
  have h251 : CO D P P := Or.inr (Or.inr (Or.inl (show P = P by bk)))
  have h264 : NE B P := by
    intro h252
    have h254 : EE E P E B := by have hr := (show EE E B E B by bk); subst h252; exact hr
    have h256 : LT E P E C := ⟨P, h6, (show EE E P E P by bk)⟩
    have h257 : LT E B E C := «lemma:lessthancongruence2» E P E C E B h256 h254
    have h259 : EE E B E C := «lemma:congruencetransitive» E B E D E C (by bk) (by bk)
    have h260 : LT E C E C := «lemma:lessthancongruence2» E B E C E C h257 h259
    have h261 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
    have h262 : BE E C C := «lemma:lessthanbetween» E C C h260 h261
    exact (show NE C C by bk) (show C = C by bk)
  have h265 : NC B P E := «lemma:NChelper» D P E B P (by bk) h249 h251 h264
  have h267 : TR E P B := (show NC E P B by bk)
  have h270 : TR E B P := (show NC E B P by bk)
  have h271 : AS P E B E B P E P D := «proposition:32» E B P D h270 h7
  have h276 : EA G D B E B D := «lemma:equalanglestransitive» G D B E D B E B D (by bk) (by bk)
  have h283 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h285 : RA B P D := «lemma:ray4» B D P (Or.inr (Or.inr (h7))) (by bk)
  have h286 : RA B D P := «lemma:ray5» B P D h285
  have h287 : EA E B P E B D := «lemma:equalangleshelper» E B P E B P E D (by bk) h283 h285
  have h288 : EA E B P G D B := «lemma:equalanglestransitive» E B P E B D G D B h287 (by bk)
  have h289 : AS B E P G D B E P D := «lemma:anglesumrespectscongruence» P E B E B P E P D B E P G D B h271 (by bk) h288
  have h294 : AS U V W G D B E P D := «lemma:angleaddition2» U V W G D B D P E E P D (by bk) (by bk)
  have h295 : AS G D B U V W E P D := («lemma:anglesumcommutative» U V W G D B D P E (by bk)).1
  have h296 : AS G D B B E P E P D := («lemma:anglesumcommutative» B E P G D B E P D h289).2
  have h297 : EA U V W B E P := «lemma:anglesubtraction» G D B U V W E P D B E P h295 h296
  have h300 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) h49
  have h301 : RA E C P := «lemma:ray4» E P C (Or.inl h6) (by bk)
  have h302 : RA E P C := «lemma:ray5» E C P h301
  have h305 : EA B E P B E C := «lemma:equalangleshelper» B E P B E P B C (by bk) h300 h302
  have h306 : EA U V W B E C := «lemma:equalanglestransitive» U V W B E P B E C h297 h305
  have h307 : AS B D C B D C B E C := «lemma:angleaddition2» B D C B D C U V W B E C h241 h306
  have h308 : DA B E C B D C := «lemma:doublesum» B D C B E C h307
  exact h308

end Euclid
