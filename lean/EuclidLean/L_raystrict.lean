import EuclidLean.Basic
import EuclidLean.L_betweennotequal

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:raystrict» (A B C : 𝕄) (h1 : RA A B C) :
    NE A C := by
  obtain ⟨J, h2⟩ := id h1
  have h3 : BE J A C := h2.1
  have h4 : NE A C := («lemma:betweennotequal» J A C h3).1
  exact h4

end Euclid
