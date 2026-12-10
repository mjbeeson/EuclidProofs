import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_8_2
import EuclidAuto.L_III_20D
import EuclidAuto.L_III_31A
import EuclidAuto.L_IV_12A
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumassociative
import EuclidAuto.L_anglesumassociative2
import EuclidAuto.L_anglesumassociative3
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_footbetween
import EuclidAuto.L_halfangleisacute
import EuclidAuto.L_hypotenuseleg
import EuclidAuto.L_layoff
import EuclidAuto.L_lessanglesum
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_rightreverse
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_supplements
import EuclidAuto.Prop01
import EuclidAuto.Prop04
import EuclidAuto.Prop05
import EuclidAuto.Prop08
import EuclidAuto.Prop09
import EuclidAuto.Prop12
import EuclidAuto.Prop19
import EuclidAuto.Prop23C
import EuclidAuto.Prop25
import EuclidAuto.Prop32
import EuclidAuto.PropIV_11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.16A» (J K P Q A : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) :
    ∃ B F G H C L E X Y, (ON B J) ∧ (ON F J) ∧ (ON G J) ∧ (ON H J) ∧ (EE A B B F) ∧ (EE B F F G) ∧ (EE F G G H) ∧ (EE G H H A) ∧ (EA H A B A B F) ∧ (EA A B F B F G) ∧ (EA B F G F G H) ∧ (EA F G H G H A) ∧ (CR A F B G) ∧ (ON C J) ∧ (ON L J) ∧ (EE A C C L) ∧ (EE C L L A) ∧ (ON E J) ∧ (ON X J) ∧ (ON Y J) ∧ (EE A X X Y) ∧ (EE X Y Y B) ∧ (EE Y B B E) ∧ (EE B E E C) := by
  obtain ⟨B, F, G, H, h3⟩ := «proposition:IV.11» J K P Q A h1 h2
  have h17 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h18 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 (by bk)
  have h19 : EE K F P Q := «axiom:circle-center-radius» J K P Q F h1 (by bk)
  have h20 : EE K G P Q := «axiom:circle-center-radius» J K P Q G h1 (by bk)
  have h21 : EE K H P Q := «axiom:circle-center-radius» J K P Q H h1 (by bk)
  have h22 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h23 : NE K B := «lemma:centernotoncircle» J K P Q B h1 (by bk)
  have h24 : NE K F := «lemma:centernotoncircle» J K P Q F h1 (by bk)
  have h25 : NE K G := «lemma:centernotoncircle» J K P Q G h1 (by bk)
  have h26 : NE P Q := «axiom:nocollapse» K G P Q h25 h20
  obtain ⟨D, h29⟩ := «lemma:extension» A K P Q (by bk) h26
  have h32 : ON D J := ⟨P, Q, K, h1, (show EE K D P Q by bk), h26⟩
  have h39 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h17 (by bk)
  have h40 : EE K A K F := «lemma:congruencetransitive» K A P Q K F h17 (by bk)
  have h41 : EE K A K G := «lemma:congruencetransitive» K A P Q K G h17 (by bk)
  have h42 : EE K A K D := «lemma:congruencetransitive» K A P Q K D h17 (by bk)
  have h43 : EE K B K F := «lemma:congruencetransitive» K B P Q K F h18 (by bk)
  have h44 : EE K B K D := «lemma:congruencetransitive» K B P Q K D h18 (by bk)
  have h45 : EE K F K A := «lemma:congruencetransitive» K F P Q K A h19 (by bk)
  have h46 : EE K F K G := «lemma:congruencetransitive» K F K A K G h45 h41
  have h47 : EE K F K H := «lemma:congruencetransitive» K F P Q K H h19 (by bk)
  have h48 : EE K F K D := «lemma:congruencetransitive» K F K A K D h45 h42
  have h49 : EE K G K D := «lemma:congruencetransitive» K G P Q K D h20 (by bk)
  have h50 : NE H A := («lemma:angledistinct» H A B A B F (by bk)).1
  have h51 : NE A B := («lemma:angledistinct» A B F B F G (by bk)).1
  have h52 : NE B F := («lemma:angledistinct» B F G F G H (by bk)).1
  have h53 : NE A F := («lemma:angledistinct» A B F B F G (by bk)).2.2.1
  have h54 : NE F G := («lemma:angledistinct» F G H G H A (by bk)).1
  have h55 : NE G H := («lemma:angledistinct» F G H G H A (by bk)).2.1
  have h56 : NE F H := («lemma:angledistinct» F G H G H A (by bk)).2.2.1
  have h57 : NE G A := («lemma:angledistinct» F G H G H A (by bk)).2.2.2.2.2
  have h61 : NE B G := («lemma:angledistinct» B F G F G H (by bk)).2.2.1
  have h62 : EE K B K G := «lemma:congruencetransitive» K B K F K G h43 h46
  have h63 : EE A B F G := «lemma:congruencetransitive» A B B F F G (by bk) (by bk)
  have h64 : EE A B G H := «lemma:congruencetransitive» A B F G G H h63 (by bk)
  have h65 : EE A B H A := «lemma:congruencetransitive» A B G H H A h64 (by bk)
  have h67 : EE B F G H := «lemma:congruencetransitive» B F F G G H (by bk) (by bk)
  have h69 : EA A B F F G H := «lemma:equalanglestransitive» A B F B F G F G H (by bk) (by bk)
  have h70 : EA A B F G H A := «lemma:equalanglestransitive» A B F F G H G H A h69 (by bk)
  have h71 : NC G H A := «lemma:equalanglesNC» A B F G H A h70
  have h73 : EA A B F A H G := «lemma:equalanglestransitive» A B F G H A A H G h70 (by bk)
  have h74 : EE A F A G := («proposition:04» B A H A F G (by bk) (by bk) h73).1
  have h75 : NC F A G := «lemma:circleNC» K F A G h45 h46 (by bk) (by bk) h54 (by bk)
  have h76 : OS F K A G := («lemma:IV.12A» J K P Q F A G h1 (by bk) h2 (by bk) h74 h75).1
  have h77 : NC F K A := («lemma:IV.12A» J K P Q F A G h1 (by bk) h2 (by bk) h74 h75).2
  have h79 : NC F G H := «lemma:circleNC» K F G H h46 h47 (by bk) h54 h56 h55
  have h80 : OS F K G H := («lemma:IV.12A» J K P Q F G H h1 (by bk) (by bk) (by bk) (by bk) h79).1
  have h81 : NC F K G := («lemma:IV.12A» J K P Q F G H h1 (by bk) (by bk) (by bk) (by bk) h79).2
  have h83 : NC A B F := «lemma:circleNC» K A B F h39 h40 (by bk) h51 h53 h52
  have h84 : OS A K B F := («lemma:IV.12A» J K P Q A B F h1 h2 (by bk) (by bk) (by bk) h83).1
  have h85 : NC A K B := («lemma:IV.12A» J K P Q A B F h1 h2 (by bk) (by bk) (by bk) h83).2
  have h87 : NC B F G := «lemma:circleNC» K B F G h43 h62 (by bk) h52 h61 h54
  have h88 : OS B K F G := («lemma:IV.12A» J K P Q B F G h1 (by bk) (by bk) (by bk) (by bk) h87).1
  have h89 : NC B K F := («lemma:IV.12A» J K P Q B F G h1 (by bk) (by bk) (by bk) (by bk) h87).2
  obtain ⟨Z, h90⟩ := (show CR A F B G by bk)
  have h94 : SS F F K A := «lemma:samesidereflexive» K A F (by bk)
  have h96 : RA A F Z := «lemma:ray4» A Z F (Or.inl (show BE A Z F by bk)) h53
  have h98 : CO K A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h99 : SS F Z K A := «lemma:sameside2» F F K A A Z h94 h98 h96
  have h101 : OS Z K A G := «lemma:planeseparation» Z F K A G (by bk) h76
  obtain ⟨T, h102⟩ := id h101
  have h108 : BE T Z B := «lemma:3.6a» G T Z B (by bk) (by bk)
  have h111 : RA T Z B := «lemma:ray4» T B Z (Or.inr (Or.inr (h108))) (by bk)
  have h112 : SS Z Z K A := «lemma:samesidereflexive» K A Z (by bk)
  have h114 : SS Z B K A := «lemma:sameside2» Z Z K A T B h112 (by bk) h111
  have h116 : SS B F K A := «lemma:samesidetransitive» B Z K A F (by bk) (by bk)
  obtain ⟨W, h117⟩ := id h84
  have h128 : ¬(K = W) := by
    intro h122
    have h124 : BE A K F := by have hr := (show BE A W F by bk); subst h122; exact hr
    have h125 : CO A K F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h124))))
    exact nc_co_false (show NC K A F by bk) (show CO K A F by bk)
  have h129 : NE K W := h128
  have h131 : RA A F W := «lemma:ray4» A W F (Or.inl (show BE A W F by bk)) h53
  have h132 : SS F W K A := «lemma:sameside2» F F K A A W h94 h98 h131
  have h133 : SS B W K A := «lemma:samesidetransitive» B F K A W h116 h132
  have h139 : ¬(BE B K W) := by
    intro h134
    have h135 : CO K A K := Or.inr (Or.inl (show K = K by bk))
    have h137 : OS B K A W := ⟨K, h134, h135, (show NC K A B by bk)⟩
    have h138 : ¬(OS B K A W) := «lemma:samenotopposite» B W K A h133
    exact h138 h137
  have h140 : (K = B) ∨ (K = W) ∨ (B = W) ∨ (BE B K W) ∨ (BE K B W) ∨ (BE K W B) := (show CO K B W by bk)
  have h141 : (B = W) ∨ (BE K B W) ∨ (BE K W B) := Or.elim h140 (fun h => False.elim (h23 h)) (fun h => Or.elim h (fun h => False.elim (h129 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h139 h)) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h156 : RA K B W := by
    rcases h141 with h143 | h148 | h152
    · have h146 : RA K B W := «lemma:ray4» K W B (Or.inr (Or.inl (show W = B by bk))) h23
      exact h146
    · have h150 : RA K B W := «lemma:ray4» K W B (Or.inr (Or.inr (h148))) h23
      exact h150
    · have h154 : RA K B W := «lemma:ray4» K W B (Or.inl h152) h23
      exact h154
  have h159 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h162 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl (show F = F by bk))) h24
  have h165 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl (show B = B by bk))) h23
  have h167 : EA A K B A K W := «lemma:equalangleshelper» A K B A K B A W (by bk) h159 h156
  have h170 : EA B K F W K F := «lemma:equalangleshelper» B K F B K F W F (by bk) h156 h162
  have h171 : AS A K B B K F A K F := ⟨W, h167, h170, (show BE A W F by bk)⟩
  have h174 : TR K A B := (show NC K A B by bk)
  have h175 : TR K B F := (show NC K B F by bk)
  have h178 : EA A K B B K F := («proposition:08» K A B K B F h174 h175 h39 h43 (by bk)).1
  have h179 : DA A K F A K B := «lemma:sumofequalsisdouble» A K B B K F A K F h178 h171
  obtain ⟨M, h180⟩ := id h76
  have h183 : OS G K A F := «lemma:oppositesidesymmetric» F K A G h76
  obtain ⟨V, h184⟩ := id h183
  have h187 : TR K F G := (show NC K F G by bk)
  have h190 : EA F K G A K B := («proposition:08» K F G K A B h187 h174 h45 (by bk) (by bk)).1
  have h192 : CO A K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A K D by bk)))))
  have h194 : CO K A K := Or.inr (Or.inl (show K = K by bk))
  have h195 : NC K D F := «lemma:NChelper» K A F K D (by bk) h194 (by bk) (by bk)
  have h198 : NC K D G := «lemma:NChelper» K A G K D (by bk) h194 (by bk) (by bk)
  have h206 : ¬(F = D) := by
    intro h200
    have h202 : BE A K F := by have hr := (show BE A K D by bk); subst h200; exact hr
    have h203 : CO A K F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h202))))
    exact nc_co_false (show NC K A F by bk) (show CO K A F by bk)
  have h207 : NE F D := h206
  have h214 : ¬(G = D) := by
    intro h208
    have h210 : BE A K G := by have hr := (show BE A K D by bk); subst h208; exact hr
    have h211 : CO A K G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h210))))
    exact nc_co_false (show NC K A G by bk) (show CO K A G by bk)
  have h215 : NE G D := h214
  have h216 : RR A F D := «lemma:III.31A» J K P Q F A D h1 (by bk) h2 h32 (by bk) (by bk) h207
  have h217 : RR A G D := «lemma:III.31A» J K P Q G A D h1 (by bk) h2 h32 (by bk) h57 h215
  have h219 : EE F D G D := «lemma:hypotenuseleg» A F D A G D h216 h217 (by bk) h74
  have h221 : TR K F D := (show NC K F D by bk)
  have h222 : TR K G D := (show NC K G D by bk)
  have h223 : EA F K D G K D := («proposition:08» K F D K G D h221 h222 h46 (by bk) h219).1
  have h243 : ¬(RA K A M) := by
    intro h224
    have h226 : EA F K A F K M := «lemma:equalangleshelper» F K A F K A F M (by bk) h162 h224
    have h230 : RA K G G := «lemma:ray4» K G G (Or.inr (Or.inl (show G = G by bk))) h25
    have h232 : EA A K G M K G := «lemma:equalangleshelper» A K G A K G M G (by bk) h224 h230
    have h233 : AO F K A F K G := ⟨F, M, G, (show BE F M G by bk), h162, h230, h226⟩
    have h235 : AO F K A A K B := «lemma:angleorderrespectscongruence» F K A F K G A K B h233 (by bk)
    have h236 : AO A K B A K F := ⟨A, W, F, (show BE A W F by bk), h159, h162, h167⟩
    have h237 : AO F K A A K F := «lemma:angleordertransitive» F K A A K B A K F h235 h236
    have h241 : AO F K A F K A := «lemma:angleorderrespectscongruence» F K A A K F F K A h237 (by bk)
    have h242 : ¬(AO F K A F K A) := «lemma:angletrichotomy» F K A F K A h241
    exact h242 h241
  have h249 : ¬(K = M) := by
    intro h244
    have h246 : BE F K G := by have hr := (show BE F M G by bk); subst h244; exact hr
    have h247 : CO F K G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h246))))
    exact nc_co_false (show NC F K G by bk) h247
  have h250 : NE K M := h249
  have h256 : ¬(A = M) := by
    intro h251
    have h253 : BE F A G := by have hr := (show BE F M G by bk); subst h251; exact hr
    have h254 : CO F A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h253))))
    exact nc_co_false (show NC F A G by bk) h254
  have h257 : NE A M := h256
  have h258 : (K = A) ∨ (K = M) ∨ (A = M) ∨ (BE A K M) ∨ (BE K A M) ∨ (BE K M A) := (show CO K A M by bk)
  have h259 : (BE A K M) ∨ (BE K A M) ∨ (BE K M A) := Or.elim h258 (fun h => False.elim (h22 h)) (fun h => Or.elim h (fun h => False.elim (h250 h)) (fun h => Or.elim h (fun h => False.elim (h257 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h294 : DA A K B F K D := by
    rcases h259 with h261 | h280 | h287
    · have h262 : RA K D M := ⟨A, h261, (show BE A K D by bk)⟩
      have h264 : EA F K D F K M := «lemma:equalangleshelper» F K D F K D F M (by bk) h162 h262
      have h268 : RA K G G := «lemma:ray4» K G G (Or.inr (Or.inl (show G = G by bk))) h25
      have h270 : EA D K G M K G := «lemma:equalangleshelper» D K G D K G M G (by bk) h262 h268
      have h271 : AS F K D D K G F K G := ⟨M, h264, h270, (show BE F M G by bk)⟩
      have h274 : EA F K D D K G := «lemma:equalanglestransitive» F K D G K D D K G h223 (by bk)
      have h275 : DA F K G F K D := «lemma:sumofequalsisdouble» F K D D K G F K G h274 h271
      have h276 : AS F K D F K D F K G := «lemma:doublesum2» F K G F K D h275
      have h277 : AS F K D F K D A K B := «lemma:anglesumcongruence» F K D F K D F K G A K B h276 h190
      have h278 : DA A K B F K D := «lemma:doublesum» F K D A K B h277
      exact h278
    · have h285 : DA A K B F K D := by
        have hf : (¬(DA A K B F K D)) → False := by
          intro h281
          have h283 : RA K A M := «lemma:ray4» K M A (Or.inr (Or.inr (h280))) (by bk)
          exact (show ¬(RA K A M) by bk) h283
        exact Classical.byContradiction hf
      exact h285
    · have h292 : DA A K B F K D := by
        have hf : (¬(DA A K B F K D)) → False := by
          intro h288
          have h290 : RA K A M := «lemma:ray4» K M A (Or.inl h287) (by bk)
          exact (show ¬(RA K A M) by bk) h290
        exact Classical.byContradiction hf
      exact h292
  obtain ⟨R, h295⟩ := «proposition:01» K D (by bk)
  have h298 : (EE K D D R) ∧ (EE D R R K) := (show EL K D R by bk)
  have h301 : NC K D R := (show TR K D R by bk)
  have h303 : NC K D B := «lemma:NChelper» K A B K D (by bk) h194 (by bk) (by bk)
  obtain ⟨N, S, h304⟩ := «proposition:23C» K D R K D B (by bk) (by bk) h303
  have h308 : NE N K := («lemma:angledistinct» N K S R K D (by bk)).1
  obtain ⟨C, h310⟩ := «lemma:layoff» K N K D (by bk) (by bk)
  have h314 : RA K S D := «lemma:ray5» K D S (by bk)
  have h315 : EA R K D C K D := «lemma:equalangleshelper» R K D N K S C D (by bk) (by bk) h314
  have h317 : EE K D R K := «lemma:congruencetransitive» K D D R R K (by bk) (by bk)
  have h319 : EE K C K R := «lemma:congruencetransitive» K C K D K R (by bk) (by bk)
  have h320 : EE C D R D := («proposition:04» K C K R D D h319 (by bk) (by bk)).1
  have h321 : EE R D D R := «cn:equalityreverse» R D
  have h323 : EE C D D R := «lemma:congruencetransitive» C D R D D R h320 h321
  have h324 : EE C D K D := «lemma:congruencetransitive» C D D R K D h323 (by bk)
  have h325 : EE K C P Q := «lemma:congruencetransitive» K C K D P Q (by bk) (by bk)
  have h326 : ON C J := ⟨P, Q, K, h1, h325, h26⟩
  have h328 : CO K K D := Or.inl (show K = K by bk)
  have h329 : SS B C K D := «lemma:sameside2» B N K D K C (by bk) h328 (by bk)
  have h332 : SS C B K A := «lemma:samesidecollinear» C B K D A (by bk) (by bk) (by bk)
  have h333 : NC C K D := «lemma:equalanglesNC» R K D C K D h315
  have h336 : TR C K D := h333
  have h337 : TR K C D := (show NC K C D by bk)
  have h339 : EE K C C D := «lemma:congruencetransitive» K C K D C D (by bk) (by bk)
  have h341 : IS C K D := ⟨h336, (show EE C K C D by bk)⟩
  have h342 : EA C K D C D K := «proposition:05» C K D h341
  have h343 : IS K C D := ⟨h337, (show EE K C K D by bk)⟩
  have h344 : EA K C D K D C := «proposition:05» K C D h343
  have h346 : TR C D K := (show NC C D K by bk)
  have h348 : AS K C D C D K C K A := «proposition:32» C D K A h346 (by bk)
  have h351 : EA K C D C D K := «lemma:equalanglestransitive» K C D K D C C D K h344 (by bk)
  have h353 : EA K C D C K D := «lemma:equalanglestransitive» K C D C D K C K D h351 (by bk)
  have h354 : AS C K D C K D C K A := «lemma:anglesumrespectscongruence» K C D C D K C K A C K D C K D h348 h353 (by bk)
  have h355 : DA C K A C K D := «lemma:doublesum» C K D C K A h354
  have h357 : AC C K D := «lemma:halfangleisacute» C K D C K D C K A h354 (by bk)
  have h358 : AS C D K C D K C K A := «lemma:anglesumrespectscongruence» C K D C K D C K A C D K C D K h354 h342 h342
  have h360 : AC C D K := «lemma:halfangleisacute» C D K C D K C K A h358 (by bk)
  obtain ⟨n, h361⟩ := «proposition:12» K D C (by bk) (by bk)
  have h362 : BE K n D := «lemma:footbetween» C n K D h361 h357 h360
  obtain ⟨j, h363⟩ := id h361
  have h367 : CO K D K := Or.inr (Or.inl (show K = K by bk))
  have h369 : CO K D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h373 : CO j n K := «lemma:collinear5» K D j n K (by bk) (by bk) (by bk) h367
  have h374 : CO j n D := «lemma:collinear5» K D j n D (by bk) (by bk) (by bk) h369
  have h375 : RR K n C := «lemma:collinearright» j n C K (by bk) h373 (by bk)
  have h376 : RR D n C := «lemma:collinearright» j n C D (by bk) h374 (by bk)
  have h377 : RR C n K := «lemma:8.2» K n C h375
  have h378 : RR C n D := «lemma:8.2» D n C h376
  have h379 : NC C n K := «lemma:rightangleNC» C n K h377
  have h380 : NE C n := («lemma:NCdistinct» C n K h379).1
  obtain ⟨L, h382⟩ := «lemma:extension» C n n C h380 (by bk)
  have h387 : EE C K L K := «lemma:rightreverse» C n K L h377 (by bk) (by bk)
  have h388 : EE C D L D := «lemma:rightreverse» C n D L h378 (by bk) (by bk)
  have h391 : EE K L P Q := «lemma:congruencetransitive» K L K C P Q (by bk) h325
  have h392 : ON L J := ⟨P, Q, K, h1, h391, h26⟩
  have h394 : CO C n L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C n L by bk)))))
  have h401 : NC K D L := by
    have hf : (CO K D L) → False := by
      intro h396
      have h397 : CO n L K := «lemma:collinear5» K D n L K (by bk) (by bk) h396 h367
      have h398 : CO n L D := «lemma:collinear5» K D n L D (by bk) (by bk) h396 h369
      have h399 : CO K D C := «lemma:collinear5» n L K D C (by bk) h397 h398 (by bk)
      exact nc_co_false (show NC K D C by bk) h399
    exact nc_of_not_co hf
  have h403 : TR K L D := (show NC K L D by bk)
  have h404 : EA C K D L K D := («proposition:08» K C D K L D h337 h403 (by bk) (by bk) h388).1
  have h408 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h410 : RA K D n := «lemma:ray4» K n D (Or.inl h362) (by bk)
  have h411 : EA C K D C K n := «lemma:equalangleshelper» C K D C K D C n (by bk) h408 h410
  have h415 : NE K L := («lemma:NCdistinct» K L D (by bk)).1
  have h417 : RA K L L := «lemma:ray4» K L L (Or.inr (Or.inl (show L = L by bk))) h415
  have h418 : EA D K L n K L := «lemma:equalangleshelper» D K L D K L n L (by bk) h410 h417
  have h419 : AS C K D D K L C K L := ⟨n, h411, h418, (show BE C n L by bk)⟩
  have h422 : EA C K D D K L := «lemma:equalanglestransitive» C K D L K D D K L h404 (by bk)
  have h423 : DA C K L C K D := «lemma:sumofequalsisdouble» C K D D K L C K L h422 h419
  have h424 : AS C K D C K D C K L := «lemma:doublesum2» C K L C K D h423
  have h425 : EA C K L C K A := «lemma:angleaddition» C K D C K D C K L C K D C K D C K A h424 (by bk) (by bk) h354
  have h427 : EE K L K A := «lemma:congruencetransitive» K L P Q K A h391 (by bk)
  have h428 : EE C L C A := («proposition:04» K C K C L A (by bk) h427 h425).1
  have h429 : EA D K C D K L := «lemma:equalanglesflip» C K D L K D h404
  have h430 : SU D K C C A := ⟨h408, (show BE D K A by bk)⟩
  have h431 : SU D K L L A := ⟨h417, (show BE D K A by bk)⟩
  have h432 : EA C K A L K A := «lemma:supplements» D K C D K L C A L A h429 h430 h431
  have h434 : EE C A L A := («proposition:04» K C K L A A (by bk) (by bk) h432).1
  have h437 : EE C L L A := «lemma:congruencetransitive» C L C A L A h428 h434
  have h439 : SS K K A F := «lemma:samesidereflexive» A F K (by bk)
  have h441 : RA A K D := «lemma:ray4» A D K (Or.inr (Or.inr ((show BE A K D by bk)))) (by bk)
  have h442 : CO A A F := Or.inl (show A = A by bk)
  have h443 : SS K D A F := «lemma:sameside2» K K A F A D h439 h442 h441
  have h444 : DA A K F A D F := «lemma:III.20D» J K P Q D A F h1 h32 h2 (by bk) h443
  have h445 : EA A K B A D F := «lemma:anglebisectorunique» A K F A K B A D F h179 h444
  have h449 : RA D A K := «lemma:ray4» D K A (Or.inl (show BE D K A by bk)) (by bk)
  have h450 : NC A D F := «lemma:NChelper» K D F A D h195 (by bk) h369 (by bk)
  have h454 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h455 : EA A D F K D F := «lemma:equalangleshelper» A D F A D F K F (by bk) h449 h454
  have h456 : EA A K B K D F := «lemma:equalanglestransitive» A K B A D F K D F h445 h455
  have h457 : AS F K D F K D A K B := «lemma:doublesum2» A K B F K D h294
  obtain ⟨e, h458⟩ := id h457
  have h461 : AO F K D A K B := ⟨A, e, B, (show BE A e B by bk), h159, h165, (show EA F K D A K e by bk)⟩
  have h463 : AO F K D K D F := «lemma:angleorderrespectscongruence» F K D A K B K D F h461 (by bk)
  have h466 : AO D K F K D F := «lemma:angleorderrespectscongruence2» F K D K D F D K F h463 (by bk)
  have h469 : AO D K F F D K := «lemma:angleorderrespectscongruence» D K F K D F F D K h466 (by bk)
  have h470 : TR F D K := (show NC F D K by bk)
  have h471 : LT F D F K := «proposition:19» F D K h470 h469
  have h473 : EE F K C D := «lemma:congruencetransitive» F K K D C D (by bk) (by bk)
  have h474 : LT F D C D := «lemma:lessthancongruence» F D F K C D h471 h473
  have h475 : EE K C K F := «lemma:congruencetransitive» K C P Q K F h325 (by bk)
  have h476 : AO F K D C K D := «proposition:25» K C D K F D h337 h221 h475 (by bk) h474
  have h478 : SS K K A B := «lemma:samesidereflexive» A B K (by bk)
  have h479 : CO A A B := Or.inl (show A = A by bk)
  have h480 : SS K D A B := «lemma:sameside2» K K A B A D h478 h479 h441
  have h481 : DA A K B A D B := «lemma:III.20D» J K P Q D A B h1 h32 h2 (by bk) h480
  have h482 : EA F K D A D B := «lemma:anglebisectorunique» A K B F K D A D B h294 h481
  have h483 : NC A D B := «lemma:NChelper» K D B A D h303 (by bk) h369 (by bk)
  have h486 : NE D B := («lemma:NCdistinct» K D B (by bk)).2.1
  have h488 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) h486
  have h489 : EA A D B K D B := «lemma:equalangleshelper» A D B A D B K B (by bk) h449 h488
  have h490 : EA F K D K D B := «lemma:equalanglestransitive» F K D A D B K D B h482 h489
  have h491 : AO A K B A K F := ⟨A, W, F, (show BE A W F by bk), h159, h162, h167⟩
  have h492 : SU A K F F D := ⟨h162, (show BE A K D by bk)⟩
  have h493 : SU A K B B D := ⟨h165, (show BE A K D by bk)⟩
  have h494 : AO F K D B K D := «lemma:supplementinequality» A K F F D A K B B D h492 h493 h491
  have h496 : AO K D B B K D := «lemma:angleorderrespectscongruence2» F K D B K D K D B h494 (by bk)
  have h498 : TR B K D := (show NC B K D by bk)
  have h499 : LT B K B D := «proposition:19» B K D h498 h496
  have h501 : EE B K C D := «lemma:congruencetransitive» B K K D C D (by bk) (by bk)
  have h502 : LT C D B D := «lemma:lessthancongruence2» B K B D C D h499 h501
  have h504 : TR K B D := (show NC K B D by bk)
  have h506 : EE K B K C := «lemma:congruencetransitive» K B P Q K C h18 (by bk)
  have h507 : AO C K D B K D := «proposition:25» K B D K C D h504 h337 h506 (by bk) h502
  have h510 : AO D K C B K D := «lemma:angleorderrespectscongruence2» C K D B K D D K C h507 (by bk)
  have h514 : AO D K C D K B := «lemma:angleorderrespectscongruence» D K C B K D D K B h510 (by bk)
  have h515 : SU D K B B A := ⟨h165, (show BE D K A by bk)⟩
  have h516 : AO B K A C K A := «lemma:supplementinequality» D K B B A D K C C A h515 h430 h514
  have h519 : AO A K B C K A := «lemma:angleorderrespectscongruence2» B K A C K A A K B h516 (by bk)
  have h520 : NC C K A := «lemma:anglesumNC» C D K C D K C K A h358
  have h524 : AO A K B A K C := «lemma:angleorderrespectscongruence» A K B C K A A K C h519 (by bk)
  have h525 : AO D K F C K D := «lemma:angleorderrespectscongruence2» F K D C K D D K F h476 (by bk)
  have h527 : AO D K F D K C := «lemma:angleorderrespectscongruence» D K F C K D D K C h525 (by bk)
  have h528 : SU D K F F A := ⟨h162, (show BE D K A by bk)⟩
  have h529 : AO C K A F K A := «lemma:supplementinequality» D K C C A D K F F A h430 h528 h527
  have h530 : AO A K C F K A := «lemma:angleorderrespectscongruence2» C K A F K A A K C h529 (by bk)
  have h534 : AO A K C A K F := «lemma:angleorderrespectscongruence» A K C F K A A K F h530 (by bk)
  have h536 : AS A K B B K C A K C := «lemma:lessanglesum» A K B C h524 (by bk)
  have h537 : SS C F K A := «lemma:samesidetransitive» C B K A F h332 h116
  have h538 : AS A K C C K F A K F := «lemma:lessanglesum» A K C F h534 h537
  have h541 : SS F C K D := «lemma:samesidecollinear» F C K A D (by bk) (by bk) (by bk)
  have h542 : AS D K F F K C D K C := «lemma:lessanglesum» D K F C h527 h541
  have h544 : AS D K F D K F A K B := «lemma:anglesumrespectscongruence» F K D F K D A K B D K F D K F h457 (by bk) (by bk)
  have h546 : AS D K C D K C C K A := «lemma:anglesumrespectscongruence» C K D C K D C K A D K C D K C h354 (by bk) (by bk)
  have h548 : AS D K C D K C A K C := «lemma:anglesumcongruence» D K C D K C C K A A K C h546 (by bk)
  have h549 : AS B K C A K B A K C := («lemma:anglesumcommutative» A K B B K C A K C h536).2
  obtain ⟨r, s, t, h550⟩ := «lemma:anglesumassociative3» D K F D K F A K B B K C A K C h544 h549
  have h551 : AS D K F B K C r s t := («lemma:anglesumcommutative» B K C D K F r s t h550).2
  have h552 : AS D K F r s t A K C := «lemma:anglesumassociative» D K F D K F A K B B K C A K C r s t h544 h536 h551
  have h553 : AS F K C D K F D K C := («lemma:anglesumcommutative» D K F F K C D K C h542).2
  obtain ⟨u, v, w, h554⟩ := «lemma:anglesumassociative3» F K C D K F D K C D K C A K C h553 h548
  have h555 : AS F K C D K C u v w := («lemma:anglesumcommutative» D K C F K C u v w h554).2
  have h556 : AS D K F u v w A K C := «lemma:anglesumassociative» D K F F K C D K C D K C A K C u v w h542 h548 h555
  have h557 : EA r s t u v w := «lemma:anglesubtraction» D K F r s t A K C u v w h552 h556
  obtain ⟨x, y, z, h558⟩ := «lemma:anglesumassociative3» F K C D K F D K C F K C u v w h553 h555
  have h559 : AS x y z D K F u v w := «lemma:anglesumassociative2» F K C D K F D K C F K C u v w x y z D K C h553 h555 h558 h542
  have h560 : AS D K F x y z u v w := («lemma:anglesumcommutative» x y z D K F u v w h559).2
  have h562 : AS D K F x y z r s t := «lemma:anglesumcongruence» D K F x y z u v w r s t h560 (by bk)
  have h563 : EA B K C x y z := «lemma:anglesubtraction» D K F B K C r s t x y z h551 h562
  have h565 : AS F K C F K C B K C := «lemma:anglesumcongruence» F K C F K C x y z B K C h558 (by bk)
  have h566 : DA B K C F K C := «lemma:doublesum» F K C B K C h565
  have h567 : NC B K C := «lemma:anglesumNC» F K C F K C B K C h565
  obtain ⟨O, h568⟩ := «proposition:09» B K C h567
  have h571 : NE K O := («lemma:angledistinct» B K O O K C (by bk)).2.1
  obtain ⟨E, h572⟩ := «lemma:layoff» K O P Q h571 h26
  have h575 : ON E J := ⟨P, Q, K, h1, (show EE K E P Q by bk), h26⟩
  obtain ⟨g, h, h576⟩ := (show IA B K C O by bk)
  have h581 : NC B K O := «lemma:equalanglesNC» O K C B K O (by bk)
  have h582 : NC O K C := «lemma:equalanglesNC» B K O O K C (by bk)
  have h586 : RA K O O := «lemma:ray4» K O O (Or.inr (Or.inl (show O = O by bk))) h571
  have h587 : EA B K O g K O := «lemma:equalangleshelper» B K O B K O g O (by bk) (by bk) h586
  have h589 : EA O K C O K h := «lemma:equalangleshelper» O K C O K C O h (by bk) h586 (by bk)
  have h590 : AS B K O O K C g K h := ⟨O, h587, h589, (show BE g O h by bk)⟩
  have h592 : EA B K C g K h := «lemma:equalangleshelper» B K C B K C g h (by bk) (by bk) (by bk)
  have h594 : AS B K O O K C B K C := «lemma:anglesumcongruence» B K O O K C g K h B K C h590 (by bk)
  have h595 : DA B K C B K O := «lemma:sumofequalsisdouble» B K O O K C B K C (by bk) h594
  have h596 : EA B K O F K C := «lemma:anglebisectorunique» B K C B K O F K C h595 h566
  have h597 : EA B K O B K E := «lemma:equalangleshelper» B K O B K O B E (by bk) h165 (by bk)
  have h599 : EA B K E F K C := «lemma:equalanglestransitive» B K E B K O F K C (by bk) h596
  have h600 : EA O K C E K C := «lemma:equalangleshelper» O K C O K C E C (by bk) (by bk) h408
  have h602 : EA E K C B K O := «lemma:equalanglestransitive» E K C O K C B K O (by bk) (by bk)
  have h603 : EA E K C F K C := «lemma:equalanglestransitive» E K C B K O F K C h602 h596
  have h604 : AS B K E E K C B K C := «lemma:anglesumrespectscongruence» B K O O K C B K C B K E E K C h594 h597 h600
  have h606 : EE K E K C := «lemma:congruencetransitive» K E P Q K C (by bk) (by bk)
  have h607 : EE K E K F := «lemma:congruencetransitive» K E K C K F h606 h475
  have h608 : EE B E F C := («proposition:04» K B K F E C h43 h606 h599).1
  have h609 : EE E C F C := («proposition:04» K E K F C C h607 (by bk) h603).1
  have h610 : AS C K F A K C A K F := («lemma:anglesumcommutative» A K C C K F A K F h538).2
  obtain ⟨l, m, o, h611⟩ := «lemma:anglesumassociative3» B K C A K B A K C C K F A K F h549 h610
  have h612 : AS B K C C K F l m o := («lemma:anglesumcommutative» C K F B K C l m o h611).2
  have h613 : AS A K B l m o A K F := «lemma:anglesumassociative» A K B B K C A K C C K F A K F l m o h536 h538 h612
  have h614 : EA l m o B K F := «lemma:anglesubtraction» A K B l m o A K F B K F h613 h171
  have h615 : AS B K C C K F B K F := «lemma:anglesumcongruence» B K C C K F l m o B K F h612 h614
  obtain ⟨c, d, h617⟩ := «proposition:23C» K B B K C A h23 h567 (by bk)
  have h621 : NE c K := («lemma:angledistinct» c K d B K C (by bk)).1
  obtain ⟨X, h623⟩ := «lemma:layoff» K c P Q (by bk) h26
  have h626 : ON X J := ⟨P, Q, K, h1, (show EE K X P Q by bk), h26⟩
  have h628 : RA K d B := «lemma:ray5» K B d (by bk)
  have h629 : EA B K C X K B := «lemma:equalangleshelper» B K C c K d X B (by bk) (by bk) h628
  have h630 : NC X K B := «lemma:equalanglesNC» B K C X K B h629
  have h634 : EA B K X B K C := «lemma:equalanglestransitive» B K X X K B B K C (by bk) (by bk)
  have h636 : CO K K B := Or.inl (show K = K by bk)
  have h637 : SS A X K B := «lemma:sameside2» A c K B K X (by bk) h636 (by bk)
  obtain ⟨q, h639⟩ := id h615
  have h642 : AO B K C B K F := ⟨B, q, F, (show BE B q F by bk), h165, h162, (show EA B K C B K q by bk)⟩
  have h645 : EA B K F B K A := «lemma:equalanglestransitive» B K F A K B B K A (by bk) (by bk)
  have h647 : AO B K X B K F := «lemma:angleorderrespectscongruence2» B K C B K F B K X h642 h634
  have h648 : AO B K X B K A := «lemma:angleorderrespectscongruence» B K X B K F B K A h647 (by bk)
  have h649 : AS B K X X K A B K A := «lemma:lessanglesum» B K X A h648 (by bk)
  have h651 : NC B K E := «lemma:equalanglesNC» F K C B K E (by bk)
  obtain ⟨a, b, h652⟩ := «proposition:23C» K B B K E A h23 h651 (by bk)
  have h656 : NE a K := («lemma:angledistinct» a K b B K E (by bk)).1
  obtain ⟨Y, h658⟩ := «lemma:layoff» K a P Q (by bk) h26
  have h661 : ON Y J := ⟨P, Q, K, h1, (show EE K Y P Q by bk), h26⟩
  have h663 : RA K b B := «lemma:ray5» K B b (by bk)
  have h664 : EA B K E Y K B := «lemma:equalangleshelper» B K E a K b Y B (by bk) (by bk) h663
  have h665 : NC Y K B := «lemma:equalanglesNC» B K E Y K B h664
  have h669 : EA B K Y B K E := «lemma:equalanglestransitive» B K Y Y K B B K E (by bk) (by bk)
  have h671 : SS A Y K B := «lemma:sameside2» A a K B K Y (by bk) h636 (by bk)
  obtain ⟨i, h673⟩ := id h604
  have h676 : AO B K E B K C := ⟨B, i, C, (show BE B i C by bk), h165, h408, (show EA B K E B K i by bk)⟩
  have h678 : AO B K Y B K C := «lemma:angleorderrespectscongruence2» B K E B K C B K Y h676 h669
  have h679 : AO B K Y B K X := «lemma:angleorderrespectscongruence» B K Y B K C B K X h678 h634
  have h680 : SS Y X K B := «lemma:samesidetransitive» Y A K B X (by bk) h637
  have h681 : AS B K Y Y K X B K X := «lemma:lessanglesum» B K Y X h679 h680
  obtain ⟨p, h682⟩ := id h681
  have h685 : NC Y K X := «lemma:equalanglesNC» p K X Y K X (by bk)
  have h687 : AS B K E Y K X B K X := «lemma:anglesumrespectscongruence» B K Y Y K X B K X B K E Y K X h681 h669 (by bk)
  have h688 : AS B K E Y K X B K C := «lemma:anglesumcongruence» B K E Y K X B K X B K C h687 h634
  have h689 : EA Y K X E K C := «lemma:anglesubtraction» B K E Y K X B K C E K C h688 h604
  obtain ⟨k, h690⟩ := id h649
  have h693 : NC X K A := «lemma:equalanglesNC» k K A X K A (by bk)
  have h695 : AS B K C X K A B K A := «lemma:anglesumrespectscongruence» B K X X K A B K A B K C X K A h649 h634 (by bk)
  have h696 : AS B K C X K A B K F := «lemma:anglesumcongruence» B K C X K A B K A B K F h695 (by bk)
  have h697 : EA X K A C K F := «lemma:anglesubtraction» B K C X K A B K F C K F h696 h615
  have h700 : EE K X K C := «lemma:congruencetransitive» K X P Q K C (by bk) (by bk)
  have h701 : EE X A C F := («proposition:04» K X K C A F h700 h40 h697).1
  have h702 : EE K Y K E := «lemma:congruencetransitive» K Y P Q K E (by bk) (by bk)
  have h703 : EE Y X E C := («proposition:04» K Y K E X C h702 h700 h689).1
  have h705 : EE B Y B E := («proposition:04» K B K B Y E (by bk) h702 h669).1
  have h708 : EE A X E C := «lemma:congruencetransitive» A X F C E C (by bk) (by bk)
  have h711 : EE A X X Y := «lemma:congruencetransitive» A X E C X Y h708 (by bk)
  have h713 : EE B E E C := «lemma:congruencetransitive» B E F C E C h608 (by bk)
  have h714 : EE Y B E C := «lemma:congruencetransitive» Y B B E E C (by bk) h713
  have h716 : EE X Y Y B := «lemma:congruencetransitive» X Y E C Y B (by bk) (by bk)
  have h717 : (ON B J) ∧ (ON F J) ∧ (ON G J) ∧ (ON H J) ∧ (EE A B B F) ∧ (EE B F F G) ∧ (EE F G G H) ∧ (EE G H H A) ∧ (EA H A B A B F) ∧ (EA A B F B F G) ∧ (EA B F G F G H) ∧ (EA F G H G H A) ∧ (CR A F B G) ∧ (ON C J) ∧ (ON L J) ∧ (EE A C C L) ∧ (EE C L L A) ∧ (ON E J) ∧ (ON X J) ∧ (ON Y J) ∧ (EE A X X Y) ∧ (EE X Y Y B) ∧ (EE Y B B E) ∧ (EE B E E C) := ⟨(show ON B J by bk), (show ON F J by bk), (show ON G J by bk), (show ON H J by bk), (show EE A B B F by bk), (show EE B F F G by bk), (show EE F G G H by bk), (show EE G H H A by bk), (show EA H A B A B F by bk), (show EA A B F B F G by bk), (show EA B F G F G H by bk), (show EA F G H G H A by bk), (show CR A F B G by bk), h326, h392, (show EE A C C L by bk), h437, h575, h626, h661, h711, h716, (show EE Y B B E by bk), h713⟩
  exact ⟨B, F, G, H, C, L, E, X, Y, h717⟩

end Euclid
