import EuclidLean.Basic
import EuclidLean.L_8_2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglereverse» (A B C D : 𝕄) (h1 : RE A B C D) :
    RE D C B A := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h3 : RR D A B := h2.1
  have h4 : RR A B C := h2.2.1
  have h5 : RR B C D := h2.2.2.1
  have h6 : RR C D A := h2.2.2.2.1
  have h7 : CR A C B D := h2.2.2.2.2
  have h8 : RR A D C := «lemma:8.2» C D A h6
  have h9 : RR D C B := «lemma:8.2» B C D h5
  have h10 : RR C B A := «lemma:8.2» A B C h4
  have h11 : RR B A D := «lemma:8.2» D A B h3
  obtain ⟨M, h12⟩ := id h7
  have h13 : BE A M C := h12.1
  have h14 : BE B M D := h12.2
  have h15 : BE C M A := «axiom:betweennesssymmetry» A M C h13
  have h16 : BE D M B := «axiom:betweennesssymmetry» B M D h14
  have h17 : CR D B C A := ⟨M, h16, h15⟩
  have h18 : (RR A D C) ∧ (RR D C B) ∧ (RR C B A) ∧ (RR B A D) ∧ (CR D B C A) := ⟨h8, h9, h10, h11, h17⟩
  have h19 : RE D C B A := ⟨h8, h9, h10, h11, h17⟩
  exact h19

end Euclid
