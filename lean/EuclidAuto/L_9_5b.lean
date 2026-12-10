import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:9.5b» (P A B C R Q : 𝕄) (h1 : OS P A B C) (h2 : BE R Q P) (h3 : NC C P R) (h4 : CO A B R) :
    OS Q A B C := by
  obtain ⟨S, h5⟩ := id h1
  obtain ⟨F, h9⟩ := «postulate:Pasch-inner» C S P R Q (by bk) h2 h3
  have h12 : CO R S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE R F S by bk))))))
  have h15 : NE A B := by
    intro h13
    have h14 : CO A B P := Or.inl h13
    exact nc_co_false (show NC A B P by bk) h14
  have h19 : CO B R S := «lemma:collinear4» A B R S (by bk) (by bk) h15
  have h22 : CO S F B := «lemma:collinear4» R S F B h12 (by bk) (by bk)
  have h42 : CO A B F := by
    have hor : (S = B) ∨ (NE S B) := Classical.byCases (fun h : S = B => Or.inl h) (fun h => Or.inr h)
    rcases hor with h26 | h38
    · have h27 : CO R S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE R F S by bk))))))
      have h28 : CO R B F := by subst h26; exact h12
      have h34 : NE R B := by
        intro h30
        have h33 : NE R B := by have hr := (show NE R S by bk); subst h26; exact hr
        exact h33 h30
      have h35 : CO B F A := «lemma:collinear4» R B F A h28 (by bk) h34
      exact (show CO A B F by bk)
    · have h39 : CO B A F := «lemma:collinear4» S B A F (by bk) (by bk) h38
      exact (show CO A B F by bk)
  have h82 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h43
      have h45 : CO B Q R := «lemma:collinear4» A B Q R h43 (by bk) h15
      have h49 : CO B R F := «lemma:collinear4» A B R F (by bk) (by bk) h15
      have h67 : CO R Q F := by
        have hor : (B = R) ∨ (NE B R) := Classical.byCases (fun h : B = R => Or.inl h) (fun h => Or.inr h)
        rcases hor with h51 | h64
        · have h54 : NE A R := by
            intro h52
            have h53 : A = B := by subst h51; exact h52
            exact h15 h53
          have h57 : CO A R F := «lemma:collinear4» B A R F (by bk) (by bk) (by bk)
          have h60 : CO A R Q := «lemma:collinear4» B A R Q (by bk) (by bk) (by bk)
          have h61 : CO R F Q := «lemma:collinear4» A R F Q h57 h60 h54
          exact (show CO R Q F by bk)
        · have h65 : CO R Q F := «lemma:collinear4» B R Q F (by bk) h49 h64
          exact h65
      have h69 : CO C F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F Q by bk)))))
      have h72 : CO Q R C := «lemma:collinear4» F Q R C (by bk) (by bk) (by bk)
      have h74 : CO R Q P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h79 : CO R C P := «lemma:collinear4» Q R C P (by bk) (by bk) (by bk)
      exact nc_co_false (show NC C P R by bk) (show CO C P R by bk)
    exact nc_of_not_co hf
  have h85 : OS Q A B C := ⟨F, (show BE Q F C by bk), h42, h82⟩
  exact h85

end Euclid
