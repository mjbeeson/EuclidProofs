import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TCreflexive» (A B C : 𝕄) (h1 : TR A B C) :
    TC A B C A B C := by
  have h5 : TC A B C A B C := ⟨(show EE A B A B by bk), (show EE B C B C by bk), (show EE A C A C by bk), h1⟩
  exact h5

end Euclid
