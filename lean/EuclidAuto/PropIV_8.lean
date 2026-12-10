import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_NChelper
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squareparallelogram
import EuclidAuto.Prop04
import EuclidAuto.Prop06
import EuclidAuto.Prop08
import EuclidAuto.Prop10
import EuclidAuto.Prop26B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.8» (A B C D : 𝕄) (h1 : SQ A B C D) :
    ∃ J M E F G H, (CI J M M E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C D J G) ∧ (TA D A J H) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G D) ∧ (BE D H A) := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h10 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h11⟩ := «lemma:diagonalsbisect» A B C D h10
  have h14 : (BE A M C) ∧ (EE A M M C) := (show MI A M C by bk)
  have h17 : (BE B M D) ∧ (EE B M M D) := (show MI B M D by bk)
  have h20 : NC A B C := «lemma:rightangleNC» A B C (by bk)
  have h21 : NC B C D := «lemma:rightangleNC» B C D (by bk)
  have h22 : NC C D A := «lemma:rightangleNC» C D A (by bk)
  have h23 : NC D A B := «lemma:rightangleNC» D A B (by bk)
  have h24 : EE B A A B := «cn:equalityreverse» B A
  have h26 : EE B C D A := «lemma:congruencetransitive» B C A B D A (by bk) (by bk)
  have h28 : RR B A D := «lemma:8.2» D A B (by bk)
  have h29 : EA A B C B A D := «lemma:Euclid4» A B C B A D (by bk) h28
  have h30 : EE A C B D := («proposition:04» B A A B C D h24 (by bk) h29).1
  have h31 : EA B A C A B D := («proposition:04» B A A B C D h24 (by bk) h29).2.1
  have h34 : EA C A B A B D := «lemma:equalanglestransitive» C A B B A C A B D (by bk) h31
  have h37 : EA C A B D B A := «lemma:equalanglestransitive» C A B A B D D B A h34 (by bk)
  have h41 : RA A C M := «lemma:ray4» A M C (Or.inl (show BE A M C by bk)) (by bk)
  have h45 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h47 : EA C A B M A B := «lemma:equalangleshelper» C A B C A B M B (by bk) h41 h45
  have h51 : RA B D M := «lemma:ray4» B M D (Or.inl (show BE B M D by bk)) (by bk)
  have h55 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h58 : EA D B A M B A := «lemma:equalangleshelper» D B A D B A M A (by bk) h51 h55
  have h60 : EA M A B D B A := «lemma:equalanglestransitive» M A B C A B D B A (by bk) h37
  have h61 : EA M A B M B A := «lemma:equalanglestransitive» M A B D B A M B A h60 h58
  have h63 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
  have h66 : NC A M B := «lemma:NChelper» A C B A M (by bk) h63 (by bk) (by bk)
  have h68 : TR M A B := (show NC M A B by bk)
  have h69 : EE M A M B := «proposition:06» M A B h68 h61
  have h76 : EE M B M C := «lemma:congruencetransitive» M B M A M C (by bk) (by bk)
  have h79 : EE M C M D := «lemma:congruencetransitive» M C M B M D (by bk) (by bk)
  have h82 : EE M D M A := «lemma:congruencetransitive» M D M C M A (by bk) (by bk)
  have h85 : EE B C C D := «lemma:congruencetransitive» B C A B C D (by bk) (by bk)
  have h87 : EE C D D A := «lemma:congruencetransitive» C D A B D A (by bk) (by bk)
  have h90 : CO B D B := Or.inr (Or.inl (show B = B by bk))
  have h91 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M D by bk)))))
  have h93 : NC B M C := «lemma:NChelper» B D C B M (by bk) h90 (by bk) (by bk)
  have h97 : CO C A C := Or.inr (Or.inl (show C = C by bk))
  have h102 : NC C M D := «lemma:NChelper» C A D C M (by bk) h97 (by bk) (by bk)
  have h104 : CO D B D := Or.inr (Or.inl (show D = D by bk))
  have h109 : NC D M A := «lemma:NChelper» D B A D M (by bk) h104 (by bk) (by bk)
  obtain ⟨E, h115⟩ := «proposition:10» A B (by bk)
  have h119 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h120 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E B by bk)))))
  have h123 : NC A E M := «lemma:NChelper» A B M A E (by bk) h119 (by bk) (by bk)
  have h125 : RR A E M := ⟨B, (show BE A E B by bk), (show EE A E B E by bk), (show EE A M B M by bk), (show NE E M by bk)⟩
  obtain ⟨F, h126⟩ := «proposition:10» B C (by bk)
  have h130 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h131 : CO B F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B F C by bk)))))
  have h134 : NC B F M := «lemma:NChelper» B C M B F (by bk) h130 (by bk) (by bk)
  have h136 : RR B F M := ⟨C, (show BE B F C by bk), (show EE B F C F by bk), (show EE B M C M by bk), (show NE F M by bk)⟩
  obtain ⟨G, h137⟩ := «proposition:10» C D (by bk)
  have h141 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h142 : CO C G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G D by bk)))))
  have h145 : NC C G M := «lemma:NChelper» C D M C G (by bk) h141 (by bk) (by bk)
  have h147 : RR C G M := ⟨D, (show BE C G D by bk), (show EE C G D G by bk), (show EE C M D M by bk), (show NE G M by bk)⟩
  obtain ⟨H, h148⟩ := «proposition:10» D A (by bk)
  have h152 : CO D A D := Or.inr (Or.inl (show D = D by bk))
  have h153 : CO D H A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H A by bk)))))
  have h156 : NC D H M := «lemma:NChelper» D A M D H (by bk) h152 (by bk) (by bk)
  have h158 : RR D H M := ⟨A, (show BE D H A by bk), (show EE D H A H by bk), (show EE D M A M by bk), (show NE H M by bk)⟩
  have h160 : TR A M B := (show NC A M B by bk)
  have h162 : TR B M C := (show NC B M C by bk)
  have h163 : EA M A B M B C := («proposition:08» A M B B M C h160 h162 (by bk) (by bk) h76).1
  have h166 : RA A B E := «lemma:ray4» A E B (Or.inl (show BE A E B by bk)) (by bk)
  have h169 : RA A M M := «lemma:ray4» A M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h170 : EA M A B M A E := «lemma:equalangleshelper» M A B M A B M E (by bk) h169 h166
  have h175 : RA B C F := «lemma:ray4» B F C (Or.inl (show BE B F C by bk)) (by bk)
  have h177 : RA B M M := «lemma:ray4» B M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h178 : EA M B C M B F := «lemma:equalangleshelper» M B C M B C M F (by bk) h177 h175
  have h180 : EA M A E M B C := «lemma:equalanglestransitive» M A E M A B M B C (by bk) h163
  have h181 : EA M A E M B F := «lemma:equalanglestransitive» M A E M B C M B F h180 h178
  have h182 : RR M E A := «lemma:8.2» A E M h125
  have h183 : RR M F B := «lemma:8.2» B F M h136
  have h184 : NC M E A := «lemma:rightangleNC» M E A h182
  have h185 : EA A E M B F M := «lemma:Euclid4» A E M B F M h125 h136
  have h187 : TR M A E := (show NC M A E by bk)
  have h188 : NC B F M := «lemma:rightangleNC» B F M h136
  have h190 : TR M B F := (show NC M B F by bk)
  have h191 : (EE A E B F) ∧ (EE M E M F) ∧ (EA A M E B M F) := «proposition:26B» M A E M B F h187 h190 h181 h185 h69
  have h194 : TR B M C := (show NC B M C by bk)
  have h196 : TR C M D := (show NC C M D by bk)
  have h197 : EA M B C M C D := («proposition:08» B M C C M D h194 h196 (by bk) h85 h79).1
  have h200 : RA B C F := «lemma:ray4» B F C (Or.inl (show BE B F C by bk)) (by bk)
  have h203 : RA B M M := «lemma:ray4» B M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h204 : EA M B C M B F := «lemma:equalangleshelper» M B C M B C M F (by bk) h203 h200
  have h209 : RA C D G := «lemma:ray4» C G D (Or.inl (show BE C G D by bk)) (by bk)
  have h211 : RA C M M := «lemma:ray4» C M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h212 : EA M C D M C G := «lemma:equalangleshelper» M C D M C D M G (by bk) h211 h209
  have h214 : EA M B F M C D := «lemma:equalanglestransitive» M B F M B C M C D (by bk) h197
  have h215 : EA M B F M C G := «lemma:equalanglestransitive» M B F M C D M C G h214 h212
  have h216 : RR M F B := «lemma:8.2» B F M h136
  have h217 : RR M G C := «lemma:8.2» C G M h147
  have h218 : NC M F B := «lemma:rightangleNC» M F B h216
  have h219 : EA B F M C G M := «lemma:Euclid4» B F M C G M h136 h147
  have h221 : TR M B F := (show NC M B F by bk)
  have h222 : NC C G M := «lemma:rightangleNC» C G M h147
  have h224 : TR M C G := (show NC M C G by bk)
  have h225 : (EE B F C G) ∧ (EE M F M G) ∧ (EA B M F C M G) := «proposition:26B» M B F M C G h221 h224 h215 h219 h76
  have h228 : TR C M D := (show NC C M D by bk)
  have h230 : TR D M A := (show NC D M A by bk)
  have h231 : EA M C D M D A := («proposition:08» C M D D M A h228 h230 (by bk) h87 h82).1
  have h234 : RA C D G := «lemma:ray4» C G D (Or.inl (show BE C G D by bk)) (by bk)
  have h237 : RA C M M := «lemma:ray4» C M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h238 : EA M C D M C G := «lemma:equalangleshelper» M C D M C D M G (by bk) h237 h234
  have h243 : RA D A H := «lemma:ray4» D H A (Or.inl (show BE D H A by bk)) (by bk)
  have h245 : RA D M M := «lemma:ray4» D M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h246 : EA M D A M D H := «lemma:equalangleshelper» M D A M D A M H (by bk) h245 h243
  have h248 : EA M C G M D A := «lemma:equalanglestransitive» M C G M C D M D A (by bk) h231
  have h249 : EA M C G M D H := «lemma:equalanglestransitive» M C G M D A M D H h248 h246
  have h250 : RR M G C := «lemma:8.2» C G M h147
  have h251 : RR M H D := «lemma:8.2» D H M h158
  have h252 : NC M G C := «lemma:rightangleNC» M G C h250
  have h253 : EA C G M D H M := «lemma:Euclid4» C G M D H M h147 h158
  have h255 : TR M C G := (show NC M C G by bk)
  have h256 : NC D H M := «lemma:rightangleNC» D H M h158
  have h258 : TR M D H := (show NC M D H by bk)
  have h259 : (EE C G D H) ∧ (EE M G M H) ∧ (EA C M G D M H) := «proposition:26B» M C G M D H h255 h258 h249 h253 h79
  obtain ⟨J, h262⟩ := «postulate:Euclid3» M E (by bk)
  have h264 : ON E J := ⟨M, E, M, h262, (show EE M E M E by bk), (show NE M E by bk)⟩
  have h266 : ON F J := ⟨M, E, M, h262, (show EE M F M E by bk), (show NE M E by bk)⟩
  have h267 : EE M E M G := «lemma:congruencetransitive» M E M F M G (by bk) (by bk)
  have h269 : ON G J := ⟨M, E, M, h262, (show EE M G M E by bk), (show NE M E by bk)⟩
  have h270 : EE M E M H := «lemma:congruencetransitive» M E M G M H h267 (by bk)
  have h272 : ON H J := ⟨M, E, M, h262, (show EE M H M E by bk), (show NE M E by bk)⟩
  have h273 : TA A B J E := «lemma:III.16C» J M M E E A B h262 h264 (by bk) h125
  have h274 : TA B C J F := «lemma:III.16C» J M M E F B C h262 h266 (by bk) h136
  have h275 : TA C D J G := «lemma:III.16C» J M M E G C D h262 h269 (by bk) h147
  have h276 : TA D A J H := «lemma:III.16C» J M M E H D A h262 h272 (by bk) h158
  exact ⟨J, M, E, F, G, H, (show (CI J M M E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C D J G) ∧ (TA D A J H) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G D) ∧ (BE D H A) by bk)⟩

end Euclid
