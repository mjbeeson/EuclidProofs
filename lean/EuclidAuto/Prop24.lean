import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray1
import EuclidAuto.L_ray2
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop04
import EuclidAuto.Prop05
import EuclidAuto.Prop16
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:24» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : AO E D F B A C) :
    LT E F B C := by
  have h6 : NC A B C := h1
  have h9 : NE A B := by
    intro h7
    have h8 : CO A B C := Or.inl h7
    exact nc_co_false h6 h8
  have h12 : NE A C := by
    intro h10
    have h11 : CO A B C := Or.inr (Or.inl h10)
    exact nc_co_false h6 h11
  have h16 : NE B C := by
    intro h14
    have h15 : CO A B C := Or.inr (Or.inr (Or.inl h14))
    exact nc_co_false h6 h15
  obtain ⟨P, T, Q, h18⟩ := id h5
  have h22 : NC B A T := «lemma:equalanglesNC» E D F B A T (by bk)
  have h25 : NE A T := by
    intro h23
    have h24 : CO B A T := Or.inr (Or.inr (Or.inl h23))
    exact nc_co_false h22 h24
  have h28 : NE A C := by
    intro h26
    have h27 : CO A B C := Or.inr (Or.inl h26)
    exact nc_co_false h6 h27
  obtain ⟨H, h29⟩ := «lemma:layoff» A T A C h25 h28
  have h33 : EE A H D F := «lemma:congruencetransitive» A H A C D F (by bk) (by bk)
  have h41 : NC H A B := by
    have hf : (CO H A B) → False := by
      intro h34
      have h35 : CO A T H := «lemma:rayimpliescollinear» A T H (by bk)
      have h37 : NE A H := «lemma:raystrict» A T H (by bk)
      have h39 : CO A B T := «lemma:collinear4» H A B T h34 (by bk) (by bk)
      exact nc_co_false h22 (show CO B A T by bk)
    exact nc_of_not_co hf
  have h44 : NE H B := by
    intro h42
    have h43 : CO H A B := Or.inr (Or.inl h42)
    exact nc_co_false h41 h43
  have h49 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h9
  have h50 : EA E D F B A H := «lemma:equalangleshelper» E D F B A T B H (by bk) h49 (by bk)
  have h52 : EA H A B F D E := «lemma:equalanglesflip» B A H E D F (by bk)
  have h53 : (EE H B F E) ∧ (EA A H B D F E) ∧ (EA A B H D E F) := «proposition:04» A H D F B E h33 (by bk) h52
  have h54 : RA A Q C := «lemma:ray5» A C Q (by bk)
  have h55 : RA A P B := «lemma:ray5» A B P (by bk)
  have h56 : CO A Q C := «lemma:rayimpliescollinear» A Q C h54
  have h57 : CO A P B := «lemma:rayimpliescollinear» A P B h55
  have h70 : NC Q A P := by
    have hf : (CO Q A P) → False := by
      intro h58
      have h62 : NE A Q := «lemma:ray2» A Q C h54
      have h64 : CO A C P := «lemma:collinear4» Q A C P (by bk) (by bk) (by bk)
      have h67 : NE A P := «lemma:raystrict» A B P (by bk)
      have h69 : CO A B C := «lemma:collinear4» P A B C (by bk) (by bk) (by bk)
      exact nc_co_false h6 h69
    exact nc_of_not_co hf
  have h71 : TR Q A P := h70
  obtain ⟨J, h74⟩ := «lemma:crossbar» Q A P T C B h71 (by bk) h54 h55
  have h78 : RA A J H := «lemma:ray3» A T J H (by bk) (by bk)
  have h98 : NC A C H := by
    have hf : (CO A C H) → False := by
      intro h80
      have h82 : NE A H := «lemma:raystrict» A J H h78
      have h84 : CO A J H := «lemma:rayimpliescollinear» A J H h78
      have h86 : CO A C J := «lemma:collinear4» H A C J (by bk) (by bk) (by bk)
      have h87 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C J B by bk)))))
      have h90 : CO J B A := «lemma:collinear4» C J B A h87 (by bk) (by bk)
      have h91 : CO A T J := «lemma:rayimpliescollinear» A T J (by bk)
      have h94 : NE A J := «lemma:raystrict» A T J (by bk)
      have h96 : CO A T B := «lemma:collinear4» J A T B (by bk) (by bk) (by bk)
      exact nc_co_false h22 (show CO B A T by bk)
    exact nc_of_not_co hf
  have h99 : TR A C H := h98
  have h100 : IS A C H := ⟨h99, (show EE A C A H by bk)⟩
  have h101 : EA A C H A H C := «proposition:05» A C H h100
  have h102 : (BE A H J) ∨ (J = H) ∨ (BE A J H) := «lemma:ray1» A J H h78
  have h265 : LT H B C B := by
    rcases h102 with h104 | h179 | h187
    · have h113 : NC C J H := by
        have hf : (CO C J H) → False := by
          intro h105
          have h106 : CO A H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h104))))
          have h111 : CO H A C := «lemma:collinear4» J H A C (by bk) (by bk) (by bk)
          exact nc_co_false h98 (show CO A C H by bk)
        exact nc_of_not_co hf
      have h114 : TR C J H := h113
      have h116 : AO J C H C H A := («proposition:16» C J H A h114 (by bk)).1
      have h119 : NC H C J := by
        have hf : (CO H C J) → False := by
          intro h117
          exact nc_co_false h113 (show CO C J H by bk)
        exact nc_of_not_co hf
      have h121 : AO H C J C H A := «lemma:angleorderrespectscongruence2» J C H C H A H C J h116 (by bk)
      have h124 : NC A H C := by
        have hf : (CO A H C) → False := by
          intro h122
          exact nc_co_false h98 (show CO A C H by bk)
        exact nc_of_not_co hf
      have h126 : AO H C J A H C := «lemma:angleorderrespectscongruence» H C J C H A A H C h121 (by bk)
      have h127 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl (show B = B by bk))) h44
      have h132 : NC C H J := by
        have hf : (CO C H J) → False := by
          intro h130
          exact nc_co_false h113 (show CO C J H by bk)
        exact nc_of_not_co hf
      have h135 : NE C H := by
        intro h133
        have h134 : CO C H J := Or.inl h133
        exact nc_co_false h132 h134
      have h137 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
      have h139 : NE C J := («lemma:angledistinct» H C J J C H (by bk)).2.1
      have h140 : NE C H := («lemma:angledistinct» C H J C H J (by bk)).1
      have h141 : AO C H J C H B := ⟨C, J, B, (show BE C J B by bk), h137, h127, (show EA C H J C H J by bk)⟩
      have h145 : NC C A H := by
        have hf : (CO C A H) → False := by
          intro h142
          exact nc_co_false (show NC A C H by bk) (show CO A C H by bk)
        exact nc_of_not_co hf
      have h146 : TR C A H := h145
      have h147 : AO A C H C H J := («proposition:16» C A H J h146 h104).1
      have h150 : AO H C J A C H := «lemma:angleorderrespectscongruence» H C J A H C A C H (by bk) (by bk)
      have h152 : AO H C J C H J := «lemma:angleordertransitive» H C J A C H C H J h150 (by bk)
      have h154 : AO H C J C H B := «lemma:angleordertransitive» H C J C H J C H B h152 (by bk)
      have h156 : RA C H H := «lemma:ray4» C H H (Or.inr (Or.inl (show H = H by bk))) h140
      have h157 : RA C J B := «lemma:ray4» C B J (Or.inr (Or.inr ((show BE C J B by bk)))) h139
      have h159 : EA H C J H C B := «lemma:equalangleshelper» H C J H C J H B (by bk) h156 h157
      have h161 : AO H C B C H B := «lemma:angleorderrespectscongruence2» H C J C H B H C B h154 (by bk)
      have h169 : NC B H C := by
        have hf : (CO B H C) → False := by
          intro h162
          have h163 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C J B by bk)))))
          have h168 : CO C H J := «lemma:collinear4» B C H J (by bk) (by bk) (by bk)
          exact nc_co_false h132 h168
        exact nc_of_not_co hf
      have h170 : TR B H C := h169
      have h172 : AO H C B B H C := «lemma:angleorderrespectscongruence» H C B C H B B H C h161 (by bk)
      have h173 : LT B H B C := «proposition:19» B H C h170 h172
      have h174 : EE B H H B := «cn:equalityreverse» B H
      have h175 : LT H B B C := «lemma:lessthancongruence2» B H B C H B h173 h174
      have h176 : EE B C C B := «cn:equalityreverse» B C
      have h177 : LT H B C B := «lemma:lessthancongruence» H B B C C B h175 h176
      exact h177
    · have h180 : BE C H B := by have hr := (show BE C J B by bk); subst h179; exact hr
      have h182 : EE B H H B := «cn:equalityreverse» B H
      have h183 : LT H B B C := ⟨H, (show BE B H C by bk), h182⟩
      have h184 : EE B C C B := «cn:equalityreverse» B C
      have h185 : LT H B C B := «lemma:lessthancongruence» H B B C C B h183 h184
      exact h185
    · have h197 : NC C J H := by
        have hf : (CO C J H) → False := by
          intro h189
          have h190 : CO A H J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h187)))))
          have h195 : CO H A C := «lemma:collinear4» J H A C (by bk) (by bk) (by bk)
          exact nc_co_false h98 (show CO A C H by bk)
        exact nc_of_not_co hf
      have h207 : NC H C B := by
        have hf : (CO H C B) → False := by
          intro h198
          have h199 : CO C J B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C J B by bk)))))
          have h204 : CO C H J := «lemma:collinear4» B C H J (by bk) (by bk) (by bk)
          exact nc_co_false (show NC C J H by bk) (show CO C J H by bk)
        exact nc_of_not_co hf
      have h213 : NE C H := by
        intro h210
        have h211 : CO C H B := Or.inl h210
        exact nc_co_false h207 (show CO H C B by bk)
      have h214 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
      have h216 : RA C B J := «lemma:ray4» C J B (Or.inl (show BE C J B by bk)) (by bk)
      have h217 : RA C H H := «lemma:ray4» C H H (Or.inr (Or.inl (show H = H by bk))) h213
      have h218 : EA H C B H C J := «lemma:equalangleshelper» H C B H C B H J (by bk) h217 h216
      have h220 : AO H C B H C A := ⟨H, J, A, (show BE H J A by bk), h217, h214, h218⟩
      have h223 : NC B C H := by
        have hf : (CO B C H) → False := by
          intro h221
          exact nc_co_false h207 (show CO H C B by bk)
        exact nc_of_not_co hf
      have h225 : AO B C H H C A := «lemma:angleorderrespectscongruence2» H C B H C A B C H h220 (by bk)
      have h228 : AO B C H A C H := «lemma:angleorderrespectscongruence» B C H H C A A C H h225 (by bk)
      have h231 : AO B C H A H C := «lemma:angleorderrespectscongruence» B C H A C H A H C h228 (by bk)
      have h234 : NC A H C := by
        have hf : (CO A H C) → False := by
          intro h232
          exact nc_co_false h98 (show CO A C H by bk)
        exact nc_of_not_co hf
      have h238 : NE H B := («lemma:angledistinct» H C B H C J h218).2.2.1
      have h239 : NE H C := («lemma:angledistinct» H C B H C J h218).1
      have h240 : NE H A := («lemma:angledistinct» H A B F D E h52).1
      have h241 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl (show C = C by bk))) h239
      have h242 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl (show B = B by bk))) h238
      have h243 : RA H A J := «lemma:ray4» H J A (Or.inl (show BE H J A by bk)) h240
      have h244 : EA A H C C H J := «lemma:equalangleshelper» A H C C H A C J (by bk) h241 h243
      have h246 : AO A H C C H B := ⟨C, J, B, (show BE C J B by bk), h241, h242, h244⟩
      have h249 : NC B H C := by
        have hf : (CO B H C) → False := by
          intro h247
          exact nc_co_false h207 (show CO H C B by bk)
        exact nc_of_not_co hf
      have h251 : AO A H C B H C := «lemma:angleorderrespectscongruence» A H C C H B B H C h246 (by bk)
      have h252 : AO B C H B H C := «lemma:angleordertransitive» B C H A H C B H C h231 h251
      have h255 : NC H C B := by
        have hf : (CO H C B) → False := by
          intro h253
          exact nc_co_false h249 (show CO B H C by bk)
        exact nc_of_not_co hf
      have h257 : AO H C B B H C := «lemma:angleorderrespectscongruence2» B C H B H C H C B h252 (by bk)
      have h258 : TR B H C := h249
      have h259 : LT B H B C := «proposition:19» B H C h258 h257
      have h260 : EE B H H B := «cn:equalityreverse» B H
      have h261 : LT H B B C := «lemma:lessthancongruence2» B H B C H B h259 h260
      have h262 : EE B C C B := «cn:equalityreverse» B C
      have h263 : LT H B C B := «lemma:lessthancongruence» H B B C C B h261 h262
      exact h263
  have h267 : EE F E E F := «cn:equalityreverse» F E
  have h268 : EE H B E F := «lemma:congruencetransitive» H B F E E F (by bk) h267
  have h269 : LT E F C B := «lemma:lessthancongruence2» H B C B E F h265 h268
  have h270 : EE C B B C := «cn:equalityreverse» C B
  have h271 : LT E F B C := «lemma:lessthancongruence» E F C B B C h269 h270
  exact h271

end Euclid
