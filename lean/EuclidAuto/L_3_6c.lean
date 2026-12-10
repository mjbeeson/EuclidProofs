import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.6c» (A B D C : 𝕄) (h1 : BE A B D) (h2 : BE B C D) :
    BE A B C := by
  have h5 : BE C B A := «lemma:3.6a» D C B A (by bk) (by bk)
  exact (show BE A B C by bk)

end Euclid
