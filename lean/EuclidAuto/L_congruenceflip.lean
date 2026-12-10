import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:congruenceflip» (A B C D : 𝕄) (h1 : EE A B C D) :
    (EE B A D C) ∧ (EE B A C D) ∧ (EE A B D C) := by
  have h2 : EE B A A B := «cn:equalityreverse» B A
  have h3 : EE C D D C := «cn:equalityreverse» C D
  have h4 : EE B A C D := «lemma:congruencetransitive» B A A B C D h2 h1
  have h5 : EE A B D C := «lemma:congruencetransitive» A B C D D C h1 h3
  have h6 : EE B A D C := «lemma:congruencetransitive» B A C D D C h4 h3
  have h7 : (EE B A D C) ∧ (EE B A C D) ∧ (EE A B D C) := ⟨h6, h4, h5⟩
  exact h7

end Euclid
