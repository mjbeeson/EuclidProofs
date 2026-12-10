import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:diagonalsmeet» (A B C D : 𝕄) (h1 : PG A B C D) :
    ∃ X, (BE A X C) ∧ (BE B X D) := by
  have h2 : PR A B C D := h1.1
  have h3 : PR A D B C := h1.2
  obtain ⟨a, b, c, d, m, h4⟩ := id h2
  have h5 : NE A B := h4.1
  have h6 : NE C D := h4.2.1
  have h7 : ¬(ME A B C D) := h4.2.2.2.2.2.2.2.2.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h8'⟩ := id h3
  have h8 : ¬(ME A D B C) := h8'.2.2.2.2.2.2.2.2.1
  have h9 : PR C D A B := «lemma:parallelsymmetric» A B C D h2
  have h10 : TP C D A B := «lemma:paralleldef2B» C D A B h9
  have h11 : SS A B C D := h10.2.2.2
  have h12 : D = D := «cn:equalityreflexive» D
  have h13 : CO D C D := Or.inr (Or.inl h12)
  have h20 : NE A D := by
    intro h14
    have h15 : CO D C A := by subst h14; exact h13
    have h16 : CO C D A := («lemma:collinearorder» D C A h15).1
    have h17 : A = A := «cn:equalityreflexive» A
    have h18 : CO A B A := Or.inr (Or.inl h17)
    have h19 : ME A B C D := ⟨A, h5, h6, h18, h16⟩
    exact h7 h19
  obtain ⟨E, h21⟩ := «lemma:extension» A D A D h20 h20
  have h22 : BE A D E := h21.1
  have h29 : NC D C A := by
    have hf : (CO D C A) → False := by
      intro h23
      have h24 : A = A := «cn:equalityreflexive» A
      have h25 : CO A B A := Or.inr (Or.inl h24)
      have h26 : CO C D A := («lemma:collinearorder» D C A h23).1
      have h27 : ME A B C D := ⟨A, h5, h6, h25, h26⟩
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h28'⟩ := id h2
      have h28 : ¬(ME A B C D) := h28'.2.2.2.2.2.2.2.2.1
      exact h28 h27
    exact nc_of_not_co hf
  have h30 : OS A D C E := ⟨D, h22, h13, h29⟩
  have h31 : SS A B C D := h11
  have h32 : SS B A D C := («lemma:samesidesymmetric» A B C D h31).2.2
  have h33 : OS B D C E := «lemma:planeseparation» B A D C E h32 h30
  obtain ⟨F, h34⟩ := id h33
  have h35 : BE B F E := h34.1
  have h36 : CO D C F := h34.2.1
  have h37 : NC D C B := h34.2.2
  have h38 : BE E F B := «axiom:betweennesssymmetry» B F E h35
  have h39 : BE E D A := «axiom:betweennesssymmetry» A D E h22
  have h40 : CO E D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))
  have h41 : NE E D := («lemma:betweennotequal» E D A h39).2.1
  have h42 : NE E A := («lemma:betweennotequal» E D A h39).2.2
  have h46 : NE B C := by
    intro h43
    have h44 : CO D B C := Or.inr (Or.inr (Or.inl h43))
    have h45 : CO D C B := («lemma:collinearorder» D B C h44).2.2.2.1
    exact nc_co_false h37 h45
  obtain ⟨S, h47⟩ := «lemma:extension» B C B C h46 h46
  have h48 : BE B C S := h47.1
  have h49 : BE S C B := «axiom:betweennesssymmetry» B C S h48
  have h50 : CO S C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h49))))
  have h51 : NE S B := («lemma:betweennotequal» S C B h49).2.2
  have h52 : NE C B := («lemma:betweennotequal» S C B h49).1
  have h76 : ¬(ME E A S B) := by
    intro h53
    obtain ⟨R, h54⟩ := id h53
    have h55 : NE E A := h42
    have h56 : NE S B := h51
    have h57 : CO E A R := h54.2.2.1
    have h58 : CO S B R := h54.2.2.2
    have h59 : CO B C S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h48))))
    have h60 : CO S B C := («lemma:collinearorder» B C S h59).2.2.1
    have h69 : CO B C R := by
      have hor : (B = R) ∨ (NE B R) := Classical.byCases (fun h : B = R => Or.inl h) (fun h => Or.inr h)
      rcases hor with h62 | h65
      · have h63 : CO B C R := Or.inr (Or.inl h62)
        exact h63
      · have h66 : CO B R C := «lemma:collinear4» S B R C h58 h60 h56
        have h67 : CO B C R := («lemma:collinearorder» B R C h66).2.2.2.1
        exact h67
    have h70 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
    have h71 : CO E A D := («lemma:collinearorder» A D E h70).2.2.1
    have h72 : NE A D := («lemma:betweennotequal» A D E h22).2.1
    have h73 : CO A D R := «lemma:collinear4» E A D R h71 h57 h55
    have h74 : (NE A D) ∧ (NE B C) ∧ (CO A D R) ∧ (CO B C R) := ⟨h20, h46, h73, h69⟩
    have h75 : ME A D B C := ⟨R, h72, h46, h73, h69⟩
    exact h8 h75
  have h77 : BE D F C := «lemma:collinearbetween» E D A S C B F h40 h50 h42 h51 h41 h52 h76 h38 h36
  have h78 : BE C F D := «axiom:betweennesssymmetry» D F C h77
  have h79 : NE A E := («lemma:betweennotequal» A D E h22).2.2
  have h80 : NE E A := «lemma:inequalitysymmetric» A E h79
  have h81 : NE B S := («lemma:betweennotequal» B C S h48).2.2
  have h82 : NE S B := «lemma:inequalitysymmetric» B S h81
  have h89 : NC E A C := by
    have hf : (CO E A C) → False := by
      intro h83
      have h84 : CO B C S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h48))))
      have h85 : CO S B C := («lemma:collinearorder» B C S h84).2.2.1
      have h86 : (NE E A) ∧ (NE S B) ∧ (CO E A C) ∧ (CO S B C) := ⟨h42, h51, h83, h85⟩
      have h87 : ME E A S B := ⟨C, h80, h82, h83, h85⟩
      have h88 : ¬(ME E A S B) := h76
      exact h88 h87
    exact nc_of_not_co hf
  obtain ⟨H, h90⟩ := «postulate:Pasch-outer» C F D E A h78 h39 h89
  have h91 : BE C H A := h90.1
  have h92 : BE E F H := h90.2
  have h93 : CO E F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h92))))
  have h94 : CO E F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
  have h95 : NE E F := («lemma:betweennotequal» E F H h92).2.1
  have h96 : NE F E := «lemma:inequalitysymmetric» E F h95
  have h97 : CO F E H := («lemma:collinearorder» E F H h93).1
  have h98 : CO F E B := («lemma:collinearorder» E F B h94).1
  have h99 : CO E H B := «lemma:collinear4» F E H B h97 h98 h96
  have h100 : BE A H C := «axiom:betweennesssymmetry» C H A h91
  have h101 : NE A E := h79
  obtain ⟨R, h102⟩ := «lemma:extension» A E A E h101 h101
  have h103 : BE A E R := h102.1
  have h104 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h103))))
  have h105 : NE A E := («lemma:betweennotequal» A E R h103).2.1
  have h106 : NE A R := («lemma:betweennotequal» A E R h103).2.2
  have h107 : NE C B := «lemma:inequalitysymmetric» B C h46
  obtain ⟨T, h108⟩ := «lemma:extension» C B C B h107 h107
  have h109 : BE C B T := h108.1
  have h136 : ¬(ME A R T C) := by
    intro h110
    obtain ⟨p, h111⟩ := id h110
    have h112 : NE A R := h106
    have h113 : NE T C := h111.2.1
    have h114 : CO A R p := h111.2.2.1
    have h115 : CO T C p := h111.2.2.2
    have h116 : CO C B T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h109))))
    have h117 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
    have h118 : A = A := «cn:equalityreflexive» A
    have h119 : CO A R A := Or.inr (Or.inl h118)
    have h120 : CO E A D := («lemma:collinearorder» A D E h117).2.2.1
    have h121 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h103))))
    have h122 : CO E A R := («lemma:collinearorder» A E R h121).1
    have h123 : NE A D := («lemma:betweennotequal» A D E h22).2.1
    have h124 : CO A D R := «lemma:collinear4» E A D R h120 h122 h80
    have h125 : CO A R D := («lemma:collinearorder» A D R h124).2.2.2.1
    have h126 : CO A D p := «lemma:collinear5» A R A D p h112 h119 h125 h114
    have h127 : CO B T C := («lemma:collinearorder» C B T h116).2.1
    have h128 : CO T C B := («lemma:collinearorder» B T C h127).2.1
    have h129 : NE C T := («lemma:betweennotequal» C B T h109).2.2
    have h130 : NE T C := «lemma:inequalitysymmetric» C T h129
    have h131 : CO C B p := «lemma:collinear4» T C B p h128 h115 h130
    have h132 : CO B C p := («lemma:collinearorder» C B p h131).1
    have h133 : (NE A D) ∧ (NE B C) ∧ (CO A D p) ∧ (CO B C p) := ⟨h20, h46, h126, h132⟩
    have h134 : ME A D B C := ⟨p, h123, h46, h126, h132⟩
    have h135 : ¬(ME A D B C) := h8
    exact h135 h134
  have h137 : BE T B C := «axiom:betweennesssymmetry» C B T h109
  have h138 : CO T B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h137))))
  have h139 : NE T C := («lemma:betweennotequal» T B C h137).2.2
  have h140 : NE B C := («lemma:betweennotequal» T B C h137).1
  have h141 : BE A H C := h100
  have h142 : CO E B H := («lemma:collinearorder» E H B h99).2.2.2.1
  have h143 : BE E H B := «lemma:collinearbetween» A E R T B C H h104 h138 h106 h139 h105 h140 h136 h141 h142
  have h144 : BE B H E := «axiom:betweennesssymmetry» E H B h143
  have h145 : BE A D E := h21.1
  have h155 : NC B E A := by
    have hf : (CO B E A) → False := by
      intro h146
      have h147 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h145))))
      have h148 : CO E A D := («lemma:collinearorder» A D E h147).2.2.1
      have h149 : CO E A B := («lemma:collinearorder» B E A h146).2.1
      have h150 : CO A D B := «lemma:collinear4» E A D B h148 h149 h80
      have h151 : B = B := «cn:equalityreflexive» B
      have h152 : CO B C B := Or.inr (Or.inl h151)
      have h153 : (NE A D) ∧ (NE B C) ∧ (CO A D B) ∧ (CO B C B) := ⟨h20, h46, h150, h152⟩
      have h154 : ME A D B C := ⟨B, h20, h140, h150, h152⟩
      exact h8 h154
    exact nc_of_not_co hf
  obtain ⟨M, h156⟩ := «postulate:Pasch-inner» B H E A D h144 h145 h155
  have h157 : BE B M D := h156.1
  have h158 : BE A M H := h156.2
  have h159 : BE A H C := «axiom:betweennesssymmetry» C H A h91
  have h160 : BE A M C := «lemma:3.6b» A M H C h158 h159
  have h161 : (BE A M C) ∧ (BE B M D) := ⟨h160, h157⟩
  exact ⟨M, h161⟩

end Euclid
