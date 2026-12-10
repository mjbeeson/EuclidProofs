import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oppositesidesymmetric» (P A B Q : 𝕄) (h1 : OS P A B Q) :
    OS Q A B P := by
  obtain ⟨R, h2⟩ := id h1
  have h3 : BE P R Q := h2.1
  have h4 : CO A B R := h2.2.1
  have h5 : NC A B P := h2.2.2
  have h8 : NE A B := by
    intro h6
    have h7 : CO A B P := Or.inl h6
    exact nc_co_false h5 h7
  have h9 : BE Q R P := «axiom:betweennesssymmetry» P R Q h3
  have h39 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h10
      have h11 : CO P R Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h12 : CO A B R := h2.2.1
      have h13 : CO B Q R := «lemma:collinear4» A B Q R h10 h12 h8
      have h14 : CO Q R B := («lemma:collinearorder» B Q R h13).2.1
      have h15 : CO Q R P := («lemma:collinearorder» P R Q h11).2.2.2.2
      have h16 : NE Q R := («lemma:betweennotequal» Q R P h9).2.1
      have h17 : CO R B P := «lemma:collinear4» Q R B P h14 h15 h16
      have h18 : CO R B A := («lemma:collinearorder» A B R h12).2.2.2.2
      have h37 : CO A P B := by
        have hor : (R = B) ∨ (NE R B) := Classical.byCases (fun h : R = B => Or.inl h) (fun h => Or.inr h)
        rcases hor with h20 | h33
        · have h21 : CO P B Q := by subst h20; exact h11
          have h22 : CO B Q P := («lemma:collinearorder» P B Q h21).2.1
          have h23 : CO B Q A := («lemma:collinearorder» A B Q h10).2.1
          have h24 : NE R Q := («lemma:betweennotequal» P R Q h3).1
          have h25 : NE B Q := by subst h20; exact h24
          have h26 : CO Q P A := «lemma:collinear4» B Q P A h22 h23 h25
          have h27 : CO Q P B := («lemma:collinearorder» B Q P h22).2.1
          have h28 : NE P Q := («lemma:betweennotequal» P R Q h3).2.2
          have h29 : NE Q P := «lemma:inequalitysymmetric» P Q h28
          have h30 : CO P A B := «lemma:collinear4» Q P A B h26 h27 h29
          have h31 : CO A P B := («lemma:collinearorder» P A B h30).1
          exact h31
        · have h34 : CO B P A := «lemma:collinear4» R B P A h17 h18 h33
          have h35 : CO A P B := («lemma:collinearorder» B P A h34).2.2.2.2
          exact h35
      have h38 : CO A B P := («lemma:collinearorder» A P B h37).2.2.2.1
      exact nc_co_false h5 h38
    exact nc_of_not_co hf
  have h40 : OS Q A B P := ⟨R, h9, h4, h39⟩
  exact h40

end Euclid
