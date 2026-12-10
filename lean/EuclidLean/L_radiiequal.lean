import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:radiiequal» (J C P Q A B : 𝕄) (h1 : CI J C P Q) (h2 : ON A J) (h3 : ON B J) :
    EE C A C B := by
  have h4 : EE C A P Q := «axiom:circle-center-radius» J C P Q A h1 h2
  have h5 : EE C B P Q := «axiom:circle-center-radius» J C P Q B h1 h3
  have h6 : EE P Q C B := «lemma:congruencesymmetric» C B P Q h5
  have h7 : EE C A C B := «lemma:congruencetransitive» C A P Q C B h4 h6
  exact h7

end Euclid
