import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crosssymmetric» (A B C D : 𝕄) (h1 : CR A B C D) :
    CR C D A B := by
  obtain ⟨Q, h2⟩ := id h1
  have h3 : BE A Q B := h2.1
  have h4 : BE C Q D := h2.2
  have h5 : (BE C Q D) ∧ (BE A Q B) := ⟨h4, h3⟩
  have h6 : CR C D A B := ⟨Q, h4, h3⟩
  exact h6

end Euclid
