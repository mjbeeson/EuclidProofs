import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_extension
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:diagonalsmeet» (A B C D : 𝕄) (h1 : PG A B C D) :
    ∃ X, (BE A X C) ∧ (BE B X D) := by
  have h2 : PR A B C D := h1.1
  have h3 : PR A D B C := h1.2
  obtain ⟨a, b, c, d, m, h4⟩ := id h2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h8'⟩ := id h3
  have h8 : ¬(ME A D B C) := h8'.2.2.2.2.2.2.2.2.1
  have h10 : TP C D A B := «lemma:paralleldef2B» C D A B (by bk)
  have h11 : SS A B C D := h10.2.2.2
  have h13 : CO D C D := Or.inr (Or.inl (show D = D by bk))
  have h20 : NE A D := by
    intro h14
    have h15 : CO D C A := by subst h14; exact h13
    have h18 : CO A B A := Or.inr (Or.inl (show A = A by bk))
    have h19 : ME A B C D := ⟨A, (show NE A B by bk), (show NE C D by bk), h18, (show CO C D A by bk)⟩
    exact (show ¬(ME A B C D) by bk) h19
  obtain ⟨E, h21⟩ := «lemma:extension» A D A D h20 h20
  have h29 : NC D C A := by
    have hf : (CO D C A) → False := by
      intro h23
      have h25 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h27 : ME A B C D := ⟨A, (show NE A B by bk), (show NE C D by bk), h25, (show CO C D A by bk)⟩
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h28'⟩ := id h2
      have h28 : ¬(ME A B C D) := h28'.2.2.2.2.2.2.2.2.1
      exact h28 h27
    exact nc_of_not_co hf
  have h30 : OS A D C E := ⟨D, (show BE A D E by bk), h13, h29⟩
  have h33 : OS B D C E := «lemma:planeseparation» B A D C E (by bk) h30
  obtain ⟨F, h34⟩ := id h33
  have h40 : CO E D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E D A by bk)))))
  have h46 : NE B C := by
    intro h43
    have h44 : CO D B C := Or.inr (Or.inr (Or.inl h43))
    exact nc_co_false (show NC D C B by bk) (show CO D C B by bk)
  obtain ⟨S, h47⟩ := «lemma:extension» B C B C h46 h46
  have h50 : CO S C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE S C B by bk)))))
  have h76 : ¬(ME E A S B) := by
    intro h53
    obtain ⟨R, h54⟩ := id h53
    have h59 : CO B C S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C S by bk)))))
    have h69 : CO B C R := by
      have hor : (B = R) ∨ (NE B R) := Classical.byCases (fun h : B = R => Or.inl h) (fun h => Or.inr h)
      rcases hor with h62 | h65
      · have h63 : CO B C R := Or.inr (Or.inl h62)
        exact h63
      · have h66 : CO B R C := «lemma:collinear4» S B R C (by bk) (by bk) (by bk)
        exact (show CO B C R by bk)
    have h70 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D E by bk)))))
    have h73 : CO A D R := «lemma:collinear4» E A D R (by bk) (by bk) (by bk)
    have h75 : ME A D B C := ⟨R, (show NE A D by bk), h46, h73, h69⟩
    exact h8 h75
  have h77 : BE D F C := «lemma:collinearbetween» E D A S C B F h40 h50 (by bk) (by bk) (by bk) (by bk) h76 (by bk) (by bk)
  have h89 : NC E A C := by
    have hf : (CO E A C) → False := by
      intro h83
      have h84 : CO B C S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C S by bk)))))
      have h87 : ME E A S B := ⟨C, (show NE E A by bk), (show NE S B by bk), h83, (show CO S B C by bk)⟩
      exact (show ¬(ME E A S B) by bk) h87
    exact nc_of_not_co hf
  obtain ⟨H, h90⟩ := «postulate:Pasch-outer» C F D E A (by bk) (by bk) h89
  have h93 : CO E F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F H by bk)))))
  have h94 : CO E F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F B by bk)))))
  have h99 : CO E H B := «lemma:collinear4» F E H B (by bk) (by bk) (by bk)
  obtain ⟨R, h102⟩ := «lemma:extension» A E A E (by bk) (by bk)
  have h104 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E R by bk)))))
  obtain ⟨T, h108⟩ := «lemma:extension» C B C B (by bk) (by bk)
  have h136 : ¬(ME A R T C) := by
    intro h110
    obtain ⟨p, h111⟩ := id h110
    have h116 : CO C B T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B T by bk)))))
    have h117 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D E by bk)))))
    have h119 : CO A R A := Or.inr (Or.inl (show A = A by bk))
    have h121 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E R by bk)))))
    have h124 : CO A D R := «lemma:collinear4» E A D R (by bk) (by bk) (by bk)
    have h126 : CO A D p := «lemma:collinear5» A R A D p (by bk) h119 (by bk) (by bk)
    have h131 : CO C B p := «lemma:collinear4» T C B p (by bk) (by bk) (by bk)
    have h134 : ME A D B C := ⟨p, (show NE A D by bk), h46, h126, (show CO B C p by bk)⟩
    exact (show ¬(ME A D B C) by bk) h134
  have h138 : CO T B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE T B C by bk)))))
  have h143 : BE E H B := «lemma:collinearbetween» A E R T B C H h104 h138 (by bk) (by bk) (by bk) (by bk) h136 (by bk) (by bk)
  have h155 : NC B E A := by
    have hf : (CO B E A) → False := by
      intro h146
      have h147 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D E by bk)))))
      have h150 : CO A D B := «lemma:collinear4» E A D B (by bk) (by bk) (by bk)
      have h152 : CO B C B := Or.inr (Or.inl (show B = B by bk))
      have h154 : ME A D B C := ⟨B, h20, (show NE B C by bk), h150, h152⟩
      exact h8 h154
    exact nc_of_not_co hf
  obtain ⟨M, h156⟩ := «postulate:Pasch-inner» B H E A D (by bk) (by bk) h155
  have h160 : BE A M C := «lemma:3.6b» A M H C (by bk) (by bk)
  exact ⟨M, (show (BE A M C) ∧ (BE B M D) by bk)⟩

end Euclid
