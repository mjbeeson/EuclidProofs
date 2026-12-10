import EuclidAuto.Basic
import EuclidAuto.L_3_6a

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:betweennotequal» (A B C : 𝕄) (h1 : BE A B C) :
    (NE B C) ∧ (NE A B) ∧ (NE A C) := by
  have h6 : NE B C := by
    intro h2
    have h3 : BE A C B := by subst h2; exact h1
    have h4 : BE B C B := «lemma:3.6a» A B C B h1 h3
    have h5 : ¬(BE B C B) := «axiom:betweennessidentity» B C
    exact h5 h4
  have h11 : NE A B := by
    intro h7
    have h8 : BE B A C := by subst h7; exact h1
    have h9 : BE A B A := «axiom:innertransitivity» A B C A h1 h8
    have h10 : ¬(BE A B A) := «axiom:betweennessidentity» A B
    exact h10 h9
  have h16 : NE A C := by
    intro h12
    have h13 : BE A B C := h1
    have h14 : BE A B A := by subst h12; exact h1
    have h15 : ¬(BE A B A) := «axiom:betweennessidentity» A B
    exact h15 h14
  have h17 : (NE B C) ∧ (NE A B) ∧ (NE A C) := ⟨h6, h11, h16⟩
  exact h17

end Euclid
