import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trapezoiddiagonals» (A B C D E : 𝕄) (h1 : PG A B C D) (h2 : BE A E D) :
    ∃ X, (BE B X D) ∧ (BE C X E) := by
  have h3 : PR A B C D := h1.1
  have h4 : PR A D B C := h1.2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h5'⟩ := id h3
  have h5 : ¬(ME A B C D) := h5'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h6'⟩ := id h3
  have h6 : NE A B := h6'.1
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h7'⟩ := id h3
  have h7 : NE C D := h7'.2.1
  obtain ⟨M, h8⟩ := «lemma:diagonalsbisect» A B C D h1
  have h11 : BE A M C := (show MI A M C by bk).1
  have h12 : EE A M M C := (show MI A M C by bk).2
  have h13 : BE B M D := (show MI B M D by bk).1
  have h14 : EE B M M D := (show MI B M D by bk).2
  have h22 : NC B D C := by
    have hf : (CO B D C) → False := by
      intro h17
      have h19 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h20 : ME A B C D := ⟨B, h6, h7, h19, (show CO C D B by bk)⟩
      exact (show ¬(ME A B C D) by bk) h20
    exact nc_of_not_co hf
  obtain ⟨P, h24⟩ := «postulate:Euclid5» A M C B D E h11 h13 h2 (by bk) (by bk) h22
  have h38 : NC B P C := by
    have hf : (CO B P C) → False := by
      intro h27
      have h29 : CO C D P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C D P by bk)))))
      have h33 : CO C B D := «lemma:collinear4» P C B D (by bk) (by bk) (by bk)
      have h35 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h36 : ME A B C D := ⟨B, h6, h7, h35, (show CO C D B by bk)⟩
      exact (show ¬(ME A B C D) by bk) h36
    exact nc_of_not_co hf
  obtain ⟨H, h39⟩ := «postulate:Pasch-inner» B E P C D (by bk) (by bk) h38
  exact ⟨H, h39⟩

end Euclid
