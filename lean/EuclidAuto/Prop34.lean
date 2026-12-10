import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.Prop26A
import EuclidAuto.Prop29B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:34» (A C D B : 𝕄) (h1 : PG A C D B) :
    (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) := by
  have h2 : (PR A C D B) ∧ (PR A B C D) := h1
  obtain ⟨M, h6⟩ := «lemma:diagonalsmeet» A C D B h1
  have h10 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M C by bk)))))
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h12'⟩ := (show PR A B C D by bk)
  have h12 : ¬(ME A B C D) := h12'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h13'⟩ := (show PR A B C D by bk)
  have h13 : NE A B := h13'.1
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h14'⟩ := (show PR A B C D by bk)
  have h14 : NE C D := h14'.2.1
  have h21 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h15
      have h18 : CO C D C := Or.inr (Or.inl (show C = C by bk))
      have h20 : ME A B C D := ⟨C, h13, h14, (show CO A B C by bk), h18⟩
      exact h12 h20
    exact nc_of_not_co hf
  have h23 : OS A B C D := ⟨M, (show BE A M D by bk), (show CO B C M by bk), h21⟩
  have h24 : EA A B C B C D := «proposition:29B» A B C D (by bk) h23
  have h32 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h25
      have h28 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h30 : ME A B C D := ⟨B, h13, h14, h28, (show CO C D B by bk)⟩
      obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h31'⟩ := (show PR A B C D by bk)
      have h31 : ¬(ME A B C D) := h31'.2.2.2.2.2.2.2.2.1
      exact h31 h30
    exact nc_of_not_co hf
  have h34 : EA A B C D C B := «lemma:equalanglestransitive» A B C B C D D C B h24 (by bk)
  have h39 : OS A C B D := ⟨M, (show BE A M D by bk), (show CO C B M by bk), (show NC C B A by bk)⟩
  have h40 : EA A C B C B D := «proposition:29B» A C B D (by bk) h39
  have h43 : EA B C A C B D := «lemma:equalanglestransitive» B C A A C B C B D (by bk) h40
  have h45 : TR A B C := (show NC A B C by bk)
  have h46 : NC D C B := «lemma:equalanglesNC» A B C D C B (by bk)
  have h47 : TR D C B := h46
  have h48 : EE B C C B := «cn:equalityreverse» B C
  have h49 : (EE A B D C) ∧ (EE A C D B) ∧ (EA B A C C D B) := «proposition:26A» A B C D C B h45 h47 (by bk) h43 h48
  have h56 : EE C B B C := «cn:equalityreverse» C B
  have h59 : TR C A B := (show NC C A B by bk)
  have h60 : TC C A B B D C := ⟨(show EE C A B D by bk), (show EE A B D C by bk), h56, h59⟩
  have h61 : EA C A B B D C := «lemma:equalanglesflip» B A C C D B (by bk)
  have h62 : EE A D D A := «cn:equalityreverse» A D
  have h65 : NE A C := («lemma:angledistinct» A C B C B D h40).1
  have h67 : NE C D := («lemma:angledistinct» B C D D C B (by bk)).2.1
  have h68 : NE B A := («lemma:angledistinct» B A C C D B (by bk)).1
  have h69 : NE D B := («lemma:angledistinct» B A C C D B (by bk)).2.2.2.2.1
  have h71 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h72 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) h67
  have h73 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) h68
  have h74 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h83 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h78
      have h80 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
      have h82 : ME A B C D := ⟨D, h13, h67, h78, h80⟩
      exact h12 h82
    exact nc_of_not_co hf
  have h84 : EA A B D D C A := ⟨A, D, D, A, h73, h74, h72, h71, (show EE B A C D by bk), (show EE B D C A by bk), h62, h83⟩
  exact (show (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) by bk)

end Euclid
