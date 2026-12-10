import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_parallelNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:35helper» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : BE A D F) (h4 : CO A E F) :
    BE A E F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : (PR E B C F) ∧ (PR E F B C) := h2
  have h13 : EE A D B C := («proposition:34» A B C D h1).1
  have h14 : EE E F B C := («proposition:34» E B C F h2).1
  have h16 : EE A D E F := «lemma:congruencetransitive» A D B C E F h13 (by bk)
  have h17 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h22 : CO A E D := «lemma:collinear4» F A E D (by bk) (by bk) (by bk)
  obtain ⟨M, h23⟩ := «lemma:diagonalsmeet» A B C D h1
  obtain ⟨m, h28⟩ := «lemma:diagonalsmeet» E B C F h2
  have h29 : NC A D B := («lemma:parallelNC» A D B C (by bk)).1
  have h30 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h32 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h33 : NC A F B := «lemma:NChelper» A D B A F h29 h32 h30 (by bk)
  obtain ⟨Q, h34⟩ := «postulate:Pasch-outer» B M D A F (by bk) h3 h33
  have h37 : CO A M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M Q by bk)))))
  have h38 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
  have h43 : CO A Q C := «lemma:collinear4» M A Q C (by bk) (by bk) (by bk)
  have h46 : CO F A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h47 : CO C C B := Or.inl (show C = C by bk)
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h50'⟩ := (show PR E F B C by bk)
  have h50 : NE B C := h50'.2.1
  have h65 : ¬(ME F A C B) := by
    intro h52
    obtain ⟨p, h53⟩ := id h52
    have h57 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    have h60 : CO A D p := «lemma:collinear4» F A D p (by bk) (by bk) (by bk)
    have h63 : ME A D B C := ⟨p, (show NE A D by bk), h50, h60, (show CO B C p by bk)⟩
    obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h64'⟩ := (show PR A D B C by bk)
    have h64 : ¬(ME A D B C) := h64'.2.2.2.2.2.2.2.2.1
    exact h64 h63
  have h68 : BE A Q C := «lemma:collinearbetween» F A A C C B Q h46 h47 (by bk) (by bk) (by bk) (by bk) h65 (by bk) (by bk)
  have h82 : NE A E := by
    intro h70
    have h72 : EE A F E F := by have hr := (show EE A F A F by bk); subst h70; exact hr
    have h75 : EE A F A D := «lemma:congruencetransitive» A F E F A D h72 (by bk)
    have h79 : LT A D A F := ⟨D, (show BE A D F by bk), (show EE A D A D by bk)⟩
    have h80 : LT A F A F := «lemma:lessthancongruence2» A D A F A F h79 (by bk)
    have h81 : ¬(LT A F A F) := «lemma:trichotomy2» A F A F h80
    exact h81 h80
  have h114 : ¬(BE A F E) := by
    intro h83
    have h85 : NC A D C := («lemma:parallelNC» A B D C (by bk)).2.1
    have h88 : NC A E C := «lemma:NChelper» A D C A E h85 h32 (by bk) (by bk)
    obtain ⟨r, h90⟩ := «postulate:Pasch-inner» C Q A E F (by bk) (by bk) (by bk)
    have h94 : NC E B F := («lemma:parallelNC» E B F C (by bk)).1
    obtain ⟨H, h96⟩ := «postulate:Pasch-outer» E r Q F B (by bk) (by bk) (by bk)
    have h99 : CO E H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H B by bk)))))
    have h100 : CO F r H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F r H by bk)))))
    have h102 : CO C r F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C r F by bk)))))
    have h106 : CO F C H := «lemma:collinear4» r F C H (by bk) (by bk) (by bk)
    obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h110'⟩ := (show PR E B F C by bk)
    have h110 : NE F C := h110'.2.1
    have h112 : ME E B F C := ⟨H, (show NE E B by bk), h110, (show CO E B H by bk), h106⟩
    obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h113'⟩ := (show PR E B F C by bk)
    have h113 : ¬(ME E B F C) := h113'.2.2.2.2.2.2.2.2.1
    exact h113 h112
  have h116 : (A = F) ∨ (A = E) ∨ (F = E) ∨ (BE F A E) ∨ (BE A F E) ∨ (BE A E F) := (show CO A F E by bk)
  have h168 : BE A E F := by
    rcases h116 with h118 | h125 | h130 | h144 | h160 | h165
    · have h123 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h119
          have h121 : BE A D A := by subst h118; exact h3
          have h122 : ¬(BE A D A) := «axiom:betweennessidentity» A D
          exact h122 h121
        exact Classical.byContradiction hf
      exact h123
    · have h128 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h126
          exact (show NE A E by bk) h125
        exact Classical.byContradiction hf
      exact h128
    · have h142 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h131
          have h133 : CO B E F := Or.inr (Or.inr (Or.inl (show E = F by bk)))
          have h136 : CO F C F := Or.inr (Or.inl (show F = F by bk))
          obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h137'⟩ := (show PR E B F C by bk)
          have h137 : NE E B := h137'.1
          obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h138'⟩ := (show PR E B F C by bk)
          have h138 : NE F C := h138'.2.1
          have h140 : ME E B F C := ⟨F, h137, h138, (show CO E B F by bk), h136⟩
          obtain ⟨v31_U, v32_V, v33_u, v34_v, v35_X, h141'⟩ := (show PR E B F C by bk)
          have h141 : ¬(ME E B F C) := h141'.2.2.2.2.2.2.2.2.1
          exact h141 h140
        exact Classical.byContradiction hf
      exact h142
    · have h158 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h145
          have h147 : LT A D A F := ⟨D, h3, (show EE A D A D by bk)⟩
          have h148 : EE A D D A := «cn:equalityreverse» A D
          have h149 : LT D A A F := «lemma:lessthancongruence2» A D A F D A h147 h148
          have h150 : EE A F F A := «cn:equalityreverse» A F
          have h151 : LT D A F A := «lemma:lessthancongruence» D A A F F A h149 h150
          have h153 : LT F A F E := ⟨A, h144, (show EE F A F A by bk)⟩
          have h154 : LT D A F E := «lemma:lessthantransitive» D A F A F E h151 h153
          have h156 : LT F E F E := «lemma:lessthancongruence2» D A F E F E h154 (by bk)
          have h157 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h156
          exact h157 h156
        exact Classical.byContradiction hf
      exact h158
    · have h163 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h161
          exact (show ¬(BE A F E) by bk) h160
        exact Classical.byContradiction hf
      exact h163
    · exact (show BE A E F by bk)
  exact h168

end Euclid
