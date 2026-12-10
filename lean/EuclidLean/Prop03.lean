import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_lessthancongruence

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:03» (C D A B E F : 𝕄) (h1 : LT C D A B) (h2 : EE E F A B) :
    ∃ X, (BE E X F) ∧ (EE E X C D) := by
  have h3 : EE A B E F := «lemma:congruencesymmetric» E F A B h2
  have h4 : LT C D E F := «lemma:lessthancongruence» C D A B E F h1 h3
  obtain ⟨G, h5⟩ := id h4
  exact ⟨G, h5⟩

end Euclid
