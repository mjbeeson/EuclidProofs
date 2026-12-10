import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglerotate» (A B C D : 𝕄) (h1 : RE A B C D) :
    RE B C D A := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h3 : RR D A B := h2.1
  have h4 : RR A B C := h2.2.1
  have h5 : RR B C D := h2.2.2.1
  have h6 : RR C D A := h2.2.2.2.1
  have h7 : CR A C B D := h2.2.2.2.2
  obtain ⟨M, h8⟩ := id h7
  have h9 : BE A M C := h8.1
  have h10 : BE B M D := h8.2
  have h11 : BE C M A := «axiom:betweennesssymmetry» A M C h9
  have h12 : CR B D C A := ⟨M, h10, h11⟩
  have h13 : RE B C D A := ⟨h4, h5, h6, h3, h12⟩
  exact h13

end Euclid
