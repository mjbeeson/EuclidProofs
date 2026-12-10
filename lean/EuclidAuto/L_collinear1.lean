import EuclidAuto.Basic
import EuclidAuto.L_equalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinear1» (A B C : 𝕄) (h1 : CO A B C) :
    CO B A C := by
  have h2 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h1
  have h24 : CO B A C := by
    rcases h2 with h4 | h8 | h11 | h14 | h17 | h20
    · have h5 : B = A := «lemma:equalitysymmetric» A B h4
      have h6 : CO B A C := Or.inl h5
      exact h6
    · have h9 : CO B A C := Or.inr (Or.inr (Or.inl h8))
      exact h9
    · have h12 : CO B A C := Or.inr (Or.inl h11)
      exact h12
    · have h15 : CO B A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
      exact h15
    · have h18 : CO B A C := Or.inr (Or.inr (Or.inr (Or.inl h17)))
      exact h18
    · have h21 : BE B C A := «axiom:betweennesssymmetry» A C B h20
      have h22 : CO B A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h21)))))
      exact h22
  exact h24

end Euclid
