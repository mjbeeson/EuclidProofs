import EuclidLean.Basic
import EuclidLean.L_betweennotequal

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthannotequal» (A B C D : 𝕄) (h1 : LT A B C D) :
    (NE A B) ∧ (NE C D) := by
  obtain ⟨E, h2⟩ := id h1
  have h3 : BE C E D := h2.1
  have h4 : EE C E A B := h2.2
  have h5 : NE C E := («lemma:betweennotequal» C E D h3).2.1
  have h6 : NE A B := «axiom:nocollapse» C E A B h5 h4
  have h7 : NE C D := («lemma:betweennotequal» C E D h3).2.2
  have h8 : (NE A B) ∧ (NE C D) := ⟨h6, h7⟩
  exact h8

end Euclid
