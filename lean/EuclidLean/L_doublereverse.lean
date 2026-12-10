import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:doublereverse» (A B C D : 𝕄) (h1 : EE A B C D) :
    (EE D C B A) ∧ (EE B A D C) := by
  have h2 : EE C D D C := «cn:equalityreverse» C D
  have h3 : EE A B D C := «lemma:congruencetransitive» A B C D D C h1 h2
  have h4 : EE B A A B := «cn:equalityreverse» B A
  have h5 : EE B A D C := «lemma:congruencetransitive» B A A B D C h4 h3
  have h6 : EE D C B A := «lemma:congruencesymmetric» B A D C h5
  have h7 : (EE D C B A) ∧ (EE B A D C) := ⟨h6, h5⟩
  exact h7

end Euclid
