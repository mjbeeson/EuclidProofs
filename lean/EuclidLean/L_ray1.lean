import EuclidLean.Basic
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray1» (A B P : 𝕄) (h1 : RA A B P) :
    (BE A P B) ∨ (B = P) ∨ (BE A B P) := by
  have h9 : (BE A P B) ∨ (B = P) ∨ (BE A B P) := by
    have hf : (¬((BE A P B) ∨ (B = P) ∨ (BE A B P))) → False := by
      intro h2
      have h3 : (¬(BE A P B)) ∧ (NE B P) ∧ (¬(BE A B P)) := ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr (Or.inl h)), fun h => h2 (Or.inr (Or.inr (h)))⟩
      have h4 : ¬(BE A P B) := h3.1
      have h5 : NE B P := h3.2.1
      have h6 : ¬(BE A B P) := h3.2.2
      have h7 : NE P B := «lemma:inequalitysymmetric» B P h5
      have h8 : BE A B P := «lemma:ray» A B P h1 h7 h4
      exact h6 h8
    exact Classical.byContradiction hf
  exact h9

end Euclid
