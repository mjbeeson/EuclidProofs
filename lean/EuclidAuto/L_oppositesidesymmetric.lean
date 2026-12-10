import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oppositesidesymmetric» (P A B Q : 𝕄) (h1 : OS P A B Q) :
    OS Q A B P := by
  obtain ⟨R, h2⟩ := id h1
  have h8 : NE A B := by
    intro h6
    have h7 : CO A B P := Or.inl h6
    exact nc_co_false (show NC A B P by bk) h7
  have h39 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h10
      have h11 : CO P R Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P R Q by bk)))))
      have h13 : CO B Q R := «lemma:collinear4» A B Q R h10 (by bk) h8
      have h17 : CO R B P := «lemma:collinear4» Q R B P (by bk) (by bk) (by bk)
      have h37 : CO A P B := by
        have hor : (R = B) ∨ (NE R B) := Classical.byCases (fun h : R = B => Or.inl h) (fun h => Or.inr h)
        rcases hor with h20 | h33
        · have h21 : CO P B Q := by subst h20; exact h11
          have h25 : NE B Q := by have hr := (show NE R Q by bk); subst h20; exact hr
          have h26 : CO Q P A := «lemma:collinear4» B Q P A (by bk) (by bk) h25
          have h30 : CO P A B := «lemma:collinear4» Q P A B h26 (by bk) (by bk)
          exact (show CO A P B by bk)
        · have h34 : CO B P A := «lemma:collinear4» R B P A h17 (by bk) h33
          exact (show CO A P B by bk)
      exact nc_co_false (show NC A B P by bk) (show CO A B P by bk)
    exact nc_of_not_co hf
  have h40 : OS Q A B P := ⟨R, (show BE Q R P by bk), (show CO A B R by bk), h39⟩
  exact h40

end Euclid
