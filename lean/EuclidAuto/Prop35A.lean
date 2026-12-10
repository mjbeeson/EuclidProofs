import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_35helper
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_ETreflexive
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGflip
import EuclidAuto.L_PGrotate
import EuclidAuto.L_PGsymmetric
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_ray4
import EuclidAuto.L_trapezoiddiagonals
import EuclidAuto.Prop04
import EuclidAuto.Prop29C
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:35A» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : BE A D F) (h4 : CO A E F) :
    EF A B C D E B C F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h9 : EE A D B C := («proposition:34» A B C D h1).1
  have h10 : EE E F B C := («proposition:34» E B C F h2).1
  have h12 : EE A D E F := «lemma:congruencetransitive» A D B C E F h9 (by bk)
  have h13 : EE E F F E := «cn:equalityreverse» E F
  have h14 : EE A D F E := «lemma:congruencetransitive» A D E F F E h12 h13
  have h16 : LT A D A F := ⟨D, h3, (show EE A D A D by bk)⟩
  have h17 : LT F E A F := «lemma:lessthancongruence2» A D A F F E h16 h14
  have h18 : EE A F F A := «cn:equalityreverse» A F
  have h19 : LT F E F A := «lemma:lessthancongruence» F E A F F A h17 h18
  obtain ⟨e, h20⟩ := id h19
  have h24 : RA F A e := «lemma:ray4» F e A (Or.inl (show BE F e A by bk)) (by bk)
  have h25 : BE A E F := «lemma:35helper» A B C D E F h1 h2 h3 h4
  have h27 : RA F A E := «lemma:ray4» F E A (Or.inl (show BE F E A by bk)) (by bk)
  have h28 : e = E := «lemma:layoffunique» F A e E h24 h27 (by bk)
  have h29 : BE F E A := by have hr := (show BE F e A by bk); subst h28; exact hr
  have h33 : TP A D B C := «lemma:paralleldef2B» A D B C (by bk)
  have h34 : SS B C A D := h33.2.2.2
  have h36 : EA F D C D A B := («proposition:29C» D C A B F (by bk) (by bk) (by bk)).1
  have h41 : NC A D C := («lemma:parallelNC» A B D C (by bk)).2.1
  have h44 : NE A D := by
    intro h42
    have h43 : CO A D C := Or.inl h42
    exact nc_co_false h41 h43
  have h46 : NC A B C := («lemma:parallelNC» A B C D (by bk)).1
  have h49 : NE A B := by
    intro h47
    have h48 : CO A B C := Or.inl h47
    exact nc_co_false h46 h48
  have h50 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h49
  have h59 : (BE A D E) ∨ (BE A E D) ∨ (D = E) := by
    have hf : (¬((BE A D E) ∨ (BE A E D) ∨ (D = E))) → False := by
      intro h51
      have h52 : (¬(BE A D E)) ∧ (¬(BE A E D)) ∧ (NE D E) := ⟨fun h => h51 (Or.inl h), fun h => h51 (Or.inr (Or.inl h)), fun h => h51 (Or.inr (Or.inr (h)))⟩
      have h58 : D = E := «axiom:connectivity» A D F E (by bk) (by bk) (by bk) (by bk)
      exact (show NE D E by bk) h58
    exact Classical.byContradiction hf
  have h72 : RA A D E := by
    rcases h59 with h61 | h64 | h67
    · have h62 : RA A D E := «lemma:ray4» A E D (Or.inr (Or.inr (h61))) (by bk)
      exact h62
    · have h65 : RA A D E := «lemma:ray4» A E D (Or.inl h64) (by bk)
      exact h65
    · have h69 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
      have h70 : RA A D E := by subst h67; exact h69
      exact h70
  have h73 : NC A D B := («lemma:parallelNC» A D B C (by bk)).1
  have h76 : EA D A B E A B := «lemma:equalangleshelper» D A B D A B E B (by bk) h72 h50
  have h77 : EA F D C E A B := «lemma:equalanglestransitive» F D C D A B E A B h36 h76
  have h78 : EE A B D C := («proposition:34» A B C D h1).2.1
  have h79 : EE D E E D := «cn:equalityreverse» D E
  have h101 : EE A E D F := by
    rcases h59 with h81 | h88 | h96
    · have h83 : BE D E F := «lemma:3.6a» A D E F h81 (by bk)
      have h85 : EE A E F D := «cn:sumofparts» A D F E E D h14 h79 h81 (by bk)
      exact (show EE A E D F by bk)
    · have h90 : BE E D F := «lemma:3.6a» A E D F h88 h3
      have h93 : EE E A D F := «lemma:differenceofparts» D E E D A F h79 (by bk) (by bk) h90
      exact (show EE A E D F by bk)
    · have h98 : EE A E E F := by subst h96; exact h12
      have h99 : EE A E D F := by subst h96; exact h12
      exact h99
  have h104 : (EE F C E B) ∧ (EA D F C A E B) ∧ (EA D C F A B E) := «proposition:04» D F A E C B (by bk) (by bk) h77
  have h109 : NC D C F := «lemma:equalanglesNC» A B E D C F (by bk)
  have h111 : TR F D C := (show NC F D C by bk)
  have h113 : TC F D C E A B := ⟨(show EE F D E A by bk), (show EE D C A B by bk), (show EE F C E B by bk), h111⟩
  have h114 : ET F D C E A B := «axiom:congruentequal» F D C E A B h113
  have h343 : EF A B C D E B C F := by
    rcases h59 with h116 | h252 | h293
    · obtain ⟨M, h118⟩ := «lemma:diagonalsmeet» A B C D (by bk)
      have h121 : NC A D B := («lemma:parallelNC» A D B C (by bk)).1
      have h122 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
      have h123 : CO A D A := Or.inr (Or.inl (show A = A by bk))
      have h125 : NC A E B := «lemma:NChelper» A D B A E h121 h123 h122 (by bk)
      obtain ⟨H, h128⟩ := «postulate:Pasch-outer» B M D A E (by bk) h116 h125
      have h131 : CO A M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M H by bk)))))
      have h132 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
      have h137 : CO A H C := «lemma:collinear4» M A H C (by bk) (by bk) (by bk)
      have h142 : NE B C := by
        intro h140
        have h141 : CO A B C := Or.inr (Or.inr (Or.inl h140))
        exact nc_co_false h46 h141
      obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h143'⟩ := (show PR A D B C by bk)
      have h143 : ¬(ME A D B C) := h143'.2.2.2.2.2.2.2.2.1
      have h160 : ¬(ME E A C B) := by
        intro h144
        obtain ⟨q, h145⟩ := id h144
        have h153 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
        have h157 : CO A D q := «lemma:collinear4» E A D q (by bk) (by bk) (by bk)
        have h159 : ME A D B C := ⟨q, (show NE A D by bk), (show NE B C by bk), h157, (show CO B C q by bk)⟩
        exact h143 h159
      have h164 : CO E A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
      have h165 : CO C C B := Or.inl (show C = C by bk)
      have h170 : BE A H C := «lemma:collinearbetween» E A A C C B H h164 h165 (by bk) (by bk) (by bk) (by bk) h160 (by bk) (by bk)
      have h173 : NC A D C := («lemma:parallelNC» A B D C (by bk)).2.1
      have h174 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
      have h175 : NC A E C := «lemma:NChelper» A D C A E h173 h123 h174 (by bk)
      obtain ⟨G, h177⟩ := «postulate:Pasch-inner» C H A E D (by bk) (by bk) (by bk)
      have h180 : BE E G B := «lemma:3.6b» E G H B (by bk) (by bk)
      have h183 : BE E G B := «lemma:3.6b» E G H B (by bk) (by bk)
      have h184 : CO E G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h183))))
      have h200 : NC D E G := by
        have hf : (CO D E G) → False := by
          intro h185
          have h190 : CO E D B := «lemma:collinear4» G E D B (by bk) (by bk) (by bk)
          have h191 : CO B C B := Or.inr (Or.inl (show B = B by bk))
          have h193 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
          have h196 : CO A D B := «lemma:collinear5» E D A D B (by bk) (by bk) h193 h190
          have h198 : ME A D B C := ⟨B, (show NE A D by bk), (show NE B C by bk), h196, h191⟩
          exact (show ¬(ME A D B C) by bk) h198
        exact nc_of_not_co hf
      have h201 : TR D E G := h200
      have h202 : ET D E G D E G := «lemma:ETreflexive» D E G h201
      have h203 : ET D E G E D G := («axiom:ETpermutation» D E G D E G h202).2.2.1
      have h205 : ET F D C A E B := («axiom:ETpermutation» F D C E A B (by bk)).2.2.1
      have h206 : ET A E B F D C := «axiom:ETsymmetric» F D C A E B h205
      have h210 : BE D E F := «lemma:3.6a» A D E F (by bk) (by bk)
      have h212 : EF A D G B F E G C := «axiom:cutoff1» A D E F E D B G C G (by bk) (by bk) (by bk) (by bk) h203 h206
      have h217 : CO E G G := Or.inr (Or.inr (Or.inl (show G = G by bk)))
      have h220 : NC B G D := «lemma:NChelper» E G D B G (by bk) (by bk) h217 (by bk)
      have h222 : CO C G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G D by bk)))))
      have h224 : CO D G G := Or.inr (Or.inr (Or.inl (show G = G by bk)))
      have h226 : NC C G B := «lemma:NChelper» D G B C G (by bk) (by bk) h224 (by bk)
      have h228 : TR G C B := (show NC G C B by bk)
      have h229 : ET G C B G C B := «lemma:ETreflexive» G C B h228
      have h230 : ET G C B G B C := («axiom:ETpermutation» G C B G C B h229).2.1
      have h234 : PG B C D A := «lemma:PGrotate» A B C D (by bk)
      have h235 : PG D A B C := «lemma:PGsymmetric» B C D A h234
      have h236 : PG A D C B := «lemma:PGflip» D A B C h235
      obtain ⟨q, h237⟩ := «lemma:diagonalsmeet» A D C B h236
      have h240 : PG B C F E := «lemma:PGrotate» E B C F h2
      have h241 : PG C F E B := «lemma:PGrotate» B C F E h240
      have h242 : PG F E B C := «lemma:PGrotate» C F E B h241
      obtain ⟨m, h243⟩ := «lemma:diagonalsmeet» F E B C h242
      have h246 : EF A D C B F E B C := «axiom:paste2» D G C E G B B C A F q m (by bk) h183 h230 (by bk) (by bk) (by bk) (by bk) (by bk)
      have h247 : EF A D C B E B C F := («axiom:EFpermutation» A D C B F E B C h246).1
      have h248 : EF E B C F A D C B := «axiom:EFsymmetric» A D C B E B C F h247
      have h249 : EF E B C F A B C D := («axiom:EFpermutation» E B C F A D C B h248).2.2.2.2.2.2
      have h250 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h249
      exact h250
    · have h254 : ET E A B F D C := «axiom:ETsymmetric» F D C E A B (by bk)
      have h255 : ET E A B D F C := («axiom:ETpermutation» E A B F D C h254).2.2.1
      obtain ⟨H, h256⟩ := «lemma:trapezoiddiagonals» A B C D E h1 h252
      have h273 : NC B E D := by
        have hf : (CO B E D) → False := by
          intro h260
          have h261 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h252))))
          have h265 : CO D A B := «lemma:collinear4» E D A B (by bk) (by bk) (by bk)
          have h268 : CO B C B := Or.inr (Or.inl (show B = B by bk))
          obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h269'⟩ := (show PR A D B C by bk)
          have h269 : NE A D := h269'.1
          obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h270'⟩ := (show PR A D B C by bk)
          have h270 : NE B C := h270'.2.1
          have h271 : ME A D B C := ⟨B, h269, h270, (show CO A D B by bk), h268⟩
          obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h272'⟩ := (show PR A D B C by bk)
          have h272 : ¬(ME A D B C) := h272'.2.2.2.2.2.2.2.2.1
          exact h272 h271
        exact nc_of_not_co hf
      have h274 : EF B E D C B E D C := «lemma:EFreflexive» B H D E C (by bk) (by bk) h273
      have h275 : EF B E D C C D E B := («axiom:EFpermutation» B E D C B E D C h274).2.1
      have h276 : EF C D E B B E D C := «axiom:EFsymmetric» B E D C C D E B h275
      have h278 : BE E D F := «lemma:3.6a» A E D F h252 h3
      have h279 : PG C D A B := «lemma:PGsymmetric» A B C D h1
      obtain ⟨p, h280⟩ := «lemma:diagonalsmeet» C D A B h279
      have h283 : PG B E F C := «lemma:PGflip» E B C F h2
      obtain ⟨m, h284⟩ := «lemma:diagonalsmeet» B E F C h283
      have h287 : EF C D A B B E F C := «axiom:paste2» D E A E D F B C C B p m (by bk) h278 h255 h276 (by bk) (by bk) (by bk) (by bk)
      have h288 : EF C D A B E B C F := («axiom:EFpermutation» C D A B B E F C h287).2.2.2.1
      have h289 : EF E B C F C D A B := «axiom:EFsymmetric» C D A B E B C F h288
      have h290 : EF E B C F A B C D := («axiom:EFpermutation» E B C F C D A B h289).2.2.1
      have h291 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h290
      exact h291
    · have h295 : ET F D C B E A := («axiom:ETpermutation» F D C E A B (by bk)).2.2.2.2
      have h296 : ET B E A F D C := «axiom:ETsymmetric» F D C B E A h295
      have h297 : ET B E A C D F := («axiom:ETpermutation» B E A F D C h296).2.2.2.1
      have h298 : NC D B C := («lemma:parallelNC» A D B C (by bk)).2.2.1
      have h299 : NC E B C := by subst h293; exact h298
      have h301 : TR B E C := (show NC B E C by bk)
      have h302 : ET B E C B E C := «lemma:ETreflexive» B E C h301
      have h303 : ET B E C C E B := («axiom:ETpermutation» B E C B E C h302).2.2.2.1
      have h304 : ET B E C C D B := by subst h293; exact h303
      have h305 : PG A B C E := by subst h293; exact h1
      obtain ⟨M, h306⟩ := «lemma:diagonalsmeet» A B C E h305
      have h310 : CO E M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E M B by bk)))))
      have h312 : PR A E B C := h305.2
      have h313 : NC A E B := («lemma:parallelNC» A E B C h312).1
      have h315 : OS A B E C := ⟨M, (show BE A M C by bk), (show CO B E M by bk), (show NC B E A by bk)⟩
      have h316 : PG D B C F := by subst h293; exact h2
      obtain ⟨m, h318⟩ := «lemma:diagonalsmeet» D B C F h316
      have h322 : CO D m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D m C by bk)))))
      have h324 : OS F C D B := ⟨m, (show BE F m B by bk), (show CO C D m by bk), (show NC C D F by bk)⟩
      obtain ⟨J, h325⟩ := «lemma:diagonalsmeet» A B C D h1
      have h328 : BE B J E := by have hr := (show BE B J D by bk); subst h293; exact hr
      obtain ⟨j, h329⟩ := «lemma:diagonalsmeet» E B C F h2
      have h331 : BE D j C := by have hr := (show BE E j C by bk); subst h293; exact hr
      have h335 : EF B A E C C F D B := «axiom:paste3» B E A C D F C B J j h297 h304 (by bk) (Or.inl h328) (by bk) (Or.inl (show BE C j D by bk))
      have h336 : EF B A E C D B C F := («axiom:EFpermutation» B A E C C F D B h335).2.2.1
      have h337 : EF B A E C E B C F := by subst h293; exact h336
      have h338 : EF E B C F B A E C := «axiom:EFsymmetric» B A E C E B C F h337
      have h339 : EF E B C F A B C E := («axiom:EFpermutation» E B C F B A E C h338).2.2.2.1
      have h340 : EF E B C F A B C D := by subst h293; exact h339
      have h341 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h340
      exact h341
  exact h343

end Euclid
