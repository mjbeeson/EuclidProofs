import EuclidAuto.Basic
import EuclidAuto.L_equalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinear2» (A B C : 𝕄) (h1 : CO A B C) :
    CO B C A := by
  have h2 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h1
  have h26 : CO B C A := by
    rcases h2 with h4 | h8 | h12 | h15 | h18 | h22
    · have h5 : B = A := «lemma:equalitysymmetric» A B h4
      have h6 : CO B C A := Or.inr (Or.inl h5)
      exact h6
    · have h9 : C = A := «lemma:equalitysymmetric» A C h8
      have h10 : CO B C A := Or.inr (Or.inr (Or.inl h9))
      exact h10
    · have h13 : CO B C A := Or.inl h12
      exact h13
    · have h16 : CO B C A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h15)))))
      exact h16
    · have h19 : BE C B A := «axiom:betweennesssymmetry» A B C h18
      have h20 : CO B C A := Or.inr (Or.inr (Or.inr (Or.inl h19)))
      exact h20
    · have h23 : BE B C A := «axiom:betweennesssymmetry» A C B h22
      have h24 : CO B C A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
      exact h24
  exact h26

end Euclid
