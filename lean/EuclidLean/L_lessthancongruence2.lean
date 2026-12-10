import EuclidLean.Basic
import EuclidLean.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthancongruence2» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : EE A B E F) :
    LT E F C D := by
  obtain ⟨G, h3⟩ := id h1
  have h4 : BE C G D := h3.1
  have h5 : EE C G A B := h3.2
  have h6 : EE C G E F := «lemma:congruencetransitive» C G A B E F h5 h2
  have h7 : LT E F C D := ⟨G, h4, h6⟩
  exact h7

end Euclid
