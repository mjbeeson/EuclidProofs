import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelNC» (A B C D : 𝕄) (h1 : PR A B C D) :
    (NC A B C) ∧ (NC A C D) ∧ (NC B C D) ∧ (NC A B D) := by
  obtain ⟨a, b, c, d, M, h2⟩ := id h1
  have h12 : NC A C D := by
    have hf : (CO A C D) → False := by
      intro h6
      have h9 : CO A B A := Or.inr (Or.inl (show A = A by bk))
      have h11 : ME A B C D := ⟨A, (show NE A B by bk), (show NE C D by bk), h9, (show CO C D A by bk)⟩
      exact (show ¬(ME A B C D) by bk) h11
    exact nc_of_not_co hf
  have h18 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h13
      have h15 : CO C D C := Or.inr (Or.inl (show C = C by bk))
      have h17 : ME A B C D := ⟨C, (show NE A B by bk), (show NE C D by bk), h13, h15⟩
      exact (show ¬(ME A B C D) by bk) h17
    exact nc_of_not_co hf
  have h25 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h19
      have h22 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h24 : ME A B C D := ⟨B, (show NE A B by bk), (show NE C D by bk), h22, (show CO C D B by bk)⟩
      exact (show ¬(ME A B C D) by bk) h24
    exact nc_of_not_co hf
  have h31 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h26
      have h28 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
      have h30 : ME A B C D := ⟨D, (show NE A B by bk), (show NE C D by bk), h26, h28⟩
      exact (show ¬(ME A B C D) by bk) h30
    exact nc_of_not_co hf
  exact (show (NC A B C) ∧ (NC A C D) ∧ (NC B C D) ∧ (NC A B D) by bk)

end Euclid
