import EuclidLean.Basic
import EuclidLean.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelNC» (A B C D : 𝕄) (h1 : PR A B C D) :
    (NC A B C) ∧ (NC A C D) ∧ (NC B C D) ∧ (NC A B D) := by
  obtain ⟨a, b, c, d, M, h2⟩ := id h1
  have h3 : NE A B := h2.1
  have h4 : NE C D := h2.2.1
  have h5 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
  have h12 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h6
      have h7 : CO C D A := («lemma:collinearorder» A C D h6).2.1
      have h8 : A = A := «cn:equalityreflexive» A
      have h9 : CO A B A := Or.inr (Or.inl h8)
      have h10 : (NE A B) ∧ (NE C D) ∧ (CO A B A) ∧ (CO C D A) := ⟨h3, h4, h9, h7⟩
      have h11 : ME A B C D := ⟨A, h3, h4, h9, h7⟩
      exact h5 h11
    exact nc_of_not_co hf
  have h18 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h13
      have h14 : C = C := «cn:equalityreflexive» C
      have h15 : CO C D C := Or.inr (Or.inl h14)
      have h16 : (NE A B) ∧ (NE C D) ∧ (CO A B C) ∧ (CO C D C) := ⟨h3, h4, h13, h15⟩
      have h17 : ME A B C D := ⟨C, h3, h4, h13, h15⟩
      exact h5 h17
    exact nc_of_not_co hf
  have h25 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h19
      have h20 : CO C D B := («lemma:collinearorder» B C D h19).2.1
      have h21 : B = B := «cn:equalityreflexive» B
      have h22 : CO A B B := Or.inr (Or.inr (Or.inl h21))
      have h23 : (NE A B) ∧ (NE C D) ∧ (CO A B B) ∧ (CO C D B) := ⟨h3, h4, h22, h20⟩
      have h24 : ME A B C D := ⟨B, h3, h4, h22, h20⟩
      exact h5 h24
    exact nc_of_not_co hf
  have h31 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h26
      have h27 : D = D := «cn:equalityreflexive» D
      have h28 : CO C D D := Or.inr (Or.inr (Or.inl h27))
      have h29 : (NE A B) ∧ (NE C D) ∧ (CO A B D) ∧ (CO C D D) := ⟨h3, h4, h26, h28⟩
      have h30 : ME A B C D := ⟨D, h3, h4, h26, h28⟩
      exact h5 h30
    exact nc_of_not_co hf
  have h32 : (NC A B C) ∧ (NC A C D) ∧ (NC B C D) ∧ (NC A B D) := ⟨h18, h12, h25, h31⟩
  exact h32

end Euclid
