import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossflip» (A B C D : 𝕄) (h1 : CR A B C D) :
    (CR B A C D) ∧ (CR A B D C) ∧ (CR B A D C) := by
  obtain ⟨Q, h2⟩ := id h1
  have h3 : BE A Q B := h2.1
  have h4 : BE C Q D := h2.2
  have h5 : BE B Q A := «axiom:betweennesssymmetry» A Q B h3
  have h6 : BE D Q C := «axiom:betweennesssymmetry» C Q D h4
  have h7 : (BE B Q A) ∧ (BE C Q D) := ⟨h5, h4⟩
  have h8 : CR B A C D := ⟨Q, h5, h4⟩
  have h9 : (BE A Q B) ∧ (BE D Q C) := ⟨h3, h6⟩
  have h10 : CR A B D C := ⟨Q, h3, h6⟩
  have h11 : (BE B Q A) ∧ (BE D Q C) := ⟨h5, h6⟩
  have h12 : CR B A D C := ⟨Q, h5, h6⟩
  have h13 : (CR B A C D) ∧ (CR A B D C) ∧ (CR B A D C) := ⟨h8, h10, h12⟩
  exact h13

end Euclid
