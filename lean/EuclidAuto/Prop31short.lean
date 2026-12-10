import EuclidAuto.Basic
import EuclidAuto.Prop31
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:31short» (B D C A : 𝕄) (h1 : BE B D C) (h2 : NC B C A) :
    ∃ X Y Z, (BE X A Y) ∧ (EA X A D A D C) ∧ (PR X Y B C) ∧ (BE X Z C) ∧ (BE A Z D) := by
  obtain ⟨E, F, S, h3⟩ := «proposition:31» B D C A h1 h2
  exact ⟨E, F, S, (show (BE E A F) ∧ (EA E A D A D C) ∧ (PR E F B C) ∧ (BE E S C) ∧ (BE A S D) by bk)⟩

end Euclid
