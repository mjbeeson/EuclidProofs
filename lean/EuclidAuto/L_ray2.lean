import EuclidAuto.Basic
import EuclidAuto.L_betweennotequal

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray2» (A B C : 𝕄) (h1 : RA A B C) :
    NE A B := by
  obtain ⟨E, h2⟩ := id h1
  have h3 : BE E A B := h2.2
  have h4 : NE A B := («lemma:betweennotequal» E A B h3).1
  exact h4

end Euclid
