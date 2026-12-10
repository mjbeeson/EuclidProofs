import EuclidLean.Basic
import EuclidLean.Prop31

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:31short» (B D C A : 𝕄) (h1 : BE B D C) (h2 : NC B C A) :
    ∃ X Y Z, (BE X A Y) ∧ (EA X A D A D C) ∧ (PR X Y B C) ∧ (BE X Z C) ∧ (BE A Z D) := by
  obtain ⟨E, F, S, h3⟩ := «proposition:31» B D C A h1 h2
  have h4 : BE E A F := h3.1
  have h5 : EA E A D A D C := h3.2.2.2.2.1
  have h6 : PR E F B C := h3.2.2.2.2.2.2.2.1
  have h7 : BE E S C := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8 : BE A S D := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h9 : (BE E A F) ∧ (EA E A D A D C) ∧ (PR E F B C) ∧ (BE E S C) ∧ (BE A S D) := ⟨h4, h5, h6, h7, h8⟩
  exact ⟨E, F, S, h9⟩

end Euclid
