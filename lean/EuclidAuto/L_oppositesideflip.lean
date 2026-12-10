import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oppositesideflip» (P A B Q : 𝕄) (h1 : OS P A B Q) :
    OS P B A Q := by
  obtain ⟨r, h2⟩ := id h1
  have h8 : OS P B A Q := ⟨r, (show BE P r Q by bk), (show CO B A r by bk), (show NC B A P by bk)⟩
  exact h8

end Euclid
