import EuclidAuto.Basic
import EuclidAuto.L_TCreflexive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ETreflexive» (A B C : 𝕄) (h1 : TR A B C) :
    ET A B C A B C := by
  have h2 : TC A B C A B C := «lemma:TCreflexive» A B C h1
  have h3 : ET A B C A B C := «axiom:congruentequal» A B C A B C h2
  exact h3

end Euclid
