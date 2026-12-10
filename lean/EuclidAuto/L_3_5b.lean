import EuclidAuto.Basic
import EuclidAuto.L_3_7a

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.5b» (A B D C : 𝕄) (h1 : BE A B D) (h2 : BE B C D) :
    BE A C D := by
  have h3 : BE A B C := «axiom:innertransitivity» A B D C h1 h2
  have h4 : BE A C D := «lemma:3.7a» A B C D h3 h2
  exact h4

end Euclid
