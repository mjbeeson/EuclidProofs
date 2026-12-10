import EuclidAuto.Basic
import EuclidAuto.L_congruencesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:congruencetransitive» (A B C D E F : 𝕄) (h1 : EE A B C D) (h2 : EE C D E F) :
    EE A B E F := by
  have h3 : EE C D A B := «lemma:congruencesymmetric» A B C D h1
  have h4 : EE A B E F := «cn:congruencetransitive» C D A B E F h3 h2
  exact h4

end Euclid
