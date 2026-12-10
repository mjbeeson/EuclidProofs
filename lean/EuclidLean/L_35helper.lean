import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_trichotomy2
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:35helper» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : BE A D F) (h4 : CO A E F) :
    BE A E F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : (PR E B C F) ∧ (PR E F B C) := h2
  have h7 : PR A B C D := h5.1
  have h8 : PR A D B C := h5.2
  have h9 : PR E B C F := h6.1
  have h10 : PR E F B C := h6.2
  have h11 : PR A B D C := («lemma:parallelflip» A B C D h7).2.1
  have h12 : PR E B F C := («lemma:parallelflip» E B C F h9).2.1
  have h13 : EE A D B C := («proposition:34» A B C D h1).1
  have h14 : EE E F B C := («proposition:34» E B C F h2).1
  have h15 : EE B C E F := «lemma:congruencesymmetric» E F B C h14
  have h16 : EE A D E F := «lemma:congruencetransitive» A D B C E F h13 h15
  have h17 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h18 : CO F A E := («lemma:collinearorder» A E F h4).2.2.1
  have h19 : CO F A D := («lemma:collinearorder» A D F h17).2.2.1
  have h20 : NE A F := («lemma:betweennotequal» A D F h3).2.2
  have h21 : NE F A := «lemma:inequalitysymmetric» A F h20
  have h22 : CO A E D := «lemma:collinear4» F A E D h18 h19 h21
  obtain ⟨M, h23⟩ := «lemma:diagonalsmeet» A B C D h1
  have h24 : BE A M C := h23.1
  have h25 : BE B M D := h23.2
  have h26 : BE D M B := «axiom:betweennesssymmetry» B M D h25
  have h27 : BE B M D := «axiom:betweennesssymmetry» D M B h26
  obtain ⟨m, h28⟩ := «lemma:diagonalsmeet» E B C F h2
  have h29 : NC A D B := («lemma:parallelNC» A D B C h8).1
  have h30 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h31 : A = A := «cn:equalityreflexive» A
  have h32 : CO A D A := Or.inr (Or.inl h31)
  have h33 : NC A F B := «lemma:NChelper» A D B A F h29 h32 h30 h20
  obtain ⟨Q, h34⟩ := «postulate:Pasch-outer» B M D A F h27 h3 h33
  have h35 : BE B Q F := h34.1
  have h36 : BE A M Q := h34.2
  have h37 : CO A M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36))))
  have h38 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))
  have h39 : CO M A Q := («lemma:collinearorder» A M Q h37).1
  have h40 : CO M A C := («lemma:collinearorder» A M C h38).1
  have h41 : NE A M := («lemma:betweennotequal» A M Q h36).2.1
  have h42 : NE M A := «lemma:inequalitysymmetric» A M h41
  have h43 : CO A Q C := «lemma:collinear4» M A Q C h39 h40 h42
  have h44 : A = A := «cn:equalityreflexive» A
  have h45 : C = C := «cn:equalityreflexive» C
  have h46 : CO F A A := Or.inr (Or.inr (Or.inl h44))
  have h47 : CO C C B := Or.inl h45
  have h48 : NE A F := («lemma:betweennotequal» A D F h3).2.2
  have h49 : NE F A := «lemma:inequalitysymmetric» A F h48
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h50'⟩ := id h10
  have h50 : NE B C := h50'.2.1
  have h51 : NE C B := «lemma:inequalitysymmetric» B C h50
  have h65 : ¬(ME F A C B) := by
    intro h52
    obtain ⟨p, h53⟩ := id h52
    have h54 : NE F A := h21
    have h55 : CO F A p := h53.2.2.1
    have h56 : CO C B p := h53.2.2.2
    have h57 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    have h58 : CO F A D := («lemma:collinearorder» A D F h57).2.2.1
    have h59 : NE A D := («lemma:betweennotequal» A D F h3).2.1
    have h60 : CO A D p := «lemma:collinear4» F A D p h58 h55 h54
    have h61 : CO B C p := («lemma:collinearorder» C B p h56).1
    have h62 : (NE A D) ∧ (NE B C) ∧ (CO A D p) ∧ (CO B C p) := ⟨h59, h50, h60, h61⟩
    have h63 : ME A D B C := ⟨p, h59, h50, h60, h61⟩
    obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h64'⟩ := id h8
    have h64 : ¬(ME A D B C) := h64'.2.2.2.2.2.2.2.2.1
    exact h64 h63
  have h66 : BE F Q B := «axiom:betweennesssymmetry» B Q F h35
  have h67 : CO A C Q := («lemma:collinearorder» A Q C h43).2.2.2.1
  have h68 : BE A Q C := «lemma:collinearbetween» F A A C C B Q h46 h47 h49 h51 h49 h51 h65 h66 h67
  have h69 : BE C Q A := «axiom:betweennesssymmetry» A Q C h68
  have h82 : NE A E := by
    intro h70
    have h71 : EE A F A F := «cn:congruencereflexive» A F
    have h72 : EE A F E F := by subst h70; exact h71
    have h73 : EE A D E F := h16
    have h74 : EE E F A D := «lemma:congruencesymmetric» A D E F h73
    have h75 : EE A F A D := «lemma:congruencetransitive» A F E F A D h72 h74
    have h76 : EE A D A F := «lemma:congruencesymmetric» A F A D h75
    have h77 : BE A D F := h3
    have h78 : EE A D A D := «cn:congruencereflexive» A D
    have h79 : LT A D A F := ⟨D, h77, h78⟩
    have h80 : LT A F A F := «lemma:lessthancongruence2» A D A F A F h79 h76
    have h81 : ¬(LT A F A F) := «lemma:trichotomy2» A F A F h80
    exact h81 h80
  have h114 : ¬(BE A F E) := by
    intro h83
    have h84 : BE E F A := «axiom:betweennesssymmetry» A F E h83
    have h85 : NC A D C := («lemma:parallelNC» A B D C h11).2.1
    have h86 : CO A D E := («lemma:collinearorder» A E D h22).2.2.2.1
    have h87 : NE A E := h82
    have h88 : NC A E C := «lemma:NChelper» A D C A E h85 h32 h86 h87
    have h89 : NC C A E := («lemma:NCorder» A E C h88).2.2.1
    obtain ⟨r, h90⟩ := «postulate:Pasch-inner» C Q A E F h69 h84 h89
    have h91 : BE C r F := h90.1
    have h92 : BE E r Q := h90.2
    have h93 : BE F Q B := h66
    have h94 : NC E B F := («lemma:parallelNC» E B F C h12).1
    have h95 : NC F B E := («lemma:NCorder» E B F h94).2.2.2.2
    obtain ⟨H, h96⟩ := «postulate:Pasch-outer» E r Q F B h92 h93 h95
    have h97 : BE E H B := h96.1
    have h98 : BE F r H := h96.2
    have h99 : CO E H B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h97))))
    have h100 : CO F r H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h98))))
    have h101 : CO E B H := («lemma:collinearorder» E H B h99).2.2.2.1
    have h102 : CO C r F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h91))))
    have h103 : CO r F C := («lemma:collinearorder» C r F h102).2.1
    have h104 : CO r F H := («lemma:collinearorder» F r H h100).1
    have h105 : NE r F := («lemma:betweennotequal» C r F h91).1
    have h106 : CO F C H := «lemma:collinear4» r F C H h103 h104 h105
    have h107 : PR E B F C := h12
    have h108 : NE B E := («lemma:NCdistinct» F B E h95).2.1
    have h109 : NE E B := «lemma:inequalitysymmetric» B E h108
    obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h110'⟩ := id h107
    have h110 : NE F C := h110'.2.1
    have h111 : (NE E B) ∧ (NE F C) ∧ (CO E B H) ∧ (CO F C H) := ⟨h109, h110, h101, h106⟩
    have h112 : ME E B F C := ⟨H, h109, h110, h101, h106⟩
    obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h113'⟩ := id h107
    have h113 : ¬(ME E B F C) := h113'.2.2.2.2.2.2.2.2.1
    exact h113 h112
  have h115 : CO A F E := («lemma:collinearorder» F A E h18).1
  have h116 : (A = F) ∨ (A = E) ∨ (F = E) ∨ (BE F A E) ∨ (BE A F E) ∨ (BE A E F) := h115
  have h168 : BE A E F := by
    rcases h116 with h118 | h125 | h130 | h144 | h160 | h165
    · have h123 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h119
          have h120 : BE A D F := h3
          have h121 : BE A D A := by subst h118; exact h3
          have h122 : ¬(BE A D A) := «axiom:betweennessidentity» A D
          exact h122 h121
        exact Classical.byContradiction hf
      exact h123
    · have h128 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h126
          have h127 : NE A E := h82
          exact h127 h125
        exact Classical.byContradiction hf
      exact h128
    · have h142 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h131
          have h132 : E = F := «lemma:equalitysymmetric» F E h130
          have h133 : CO B E F := Or.inr (Or.inr (Or.inl h132))
          have h134 : CO E B F := («lemma:collinearorder» B E F h133).1
          have h135 : F = F := «cn:equalityreflexive» F
          have h136 : CO F C F := Or.inr (Or.inl h135)
          obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h137'⟩ := id h12
          have h137 : NE E B := h137'.1
          obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h138'⟩ := id h12
          have h138 : NE F C := h138'.2.1
          have h139 : (NE E B) ∧ (NE F C) ∧ (CO E B F) ∧ (CO F C F) := ⟨h137, h138, h134, h136⟩
          have h140 : ME E B F C := ⟨F, h137, h138, h134, h136⟩
          obtain ⟨v31_U, v32_V, v33_u, v34_v, v35_X, h141'⟩ := id h12
          have h141 : ¬(ME E B F C) := h141'.2.2.2.2.2.2.2.2.1
          exact h141 h140
        exact Classical.byContradiction hf
      exact h142
    · have h158 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h145
          have h146 : EE A D A D := «cn:congruencereflexive» A D
          have h147 : LT A D A F := ⟨D, h3, h146⟩
          have h148 : EE A D D A := «cn:equalityreverse» A D
          have h149 : LT D A A F := «lemma:lessthancongruence2» A D A F D A h147 h148
          have h150 : EE A F F A := «cn:equalityreverse» A F
          have h151 : LT D A F A := «lemma:lessthancongruence» D A A F F A h149 h150
          have h152 : EE F A F A := «cn:congruencereflexive» F A
          have h153 : LT F A F E := ⟨A, h144, h152⟩
          have h154 : LT D A F E := «lemma:lessthantransitive» D A F A F E h151 h153
          have h155 : EE D A F E := («lemma:congruenceflip» A D E F h16).1
          have h156 : LT F E F E := «lemma:lessthancongruence2» D A F E F E h154 h155
          have h157 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h156
          exact h157 h156
        exact Classical.byContradiction hf
      exact h158
    · have h163 : BE A E F := by
        have hf : (¬(BE A E F)) → False := by
          intro h161
          have h162 : ¬(BE A F E) := h114
          exact h162 h160
        exact Classical.byContradiction hf
      exact h163
    · have h166 : BE A E F := h165
      exact h166
  exact h168

end Euclid
