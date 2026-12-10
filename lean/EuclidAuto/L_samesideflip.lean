import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesideflip» (P Q A B : 𝕄) (h1 : SS P Q A B) :
    SS P Q B A := by
  obtain ⟨r, p, q, h2⟩ := id h1
  have h13 : SS P Q B A := ⟨r, p, q, (show CO B A p by bk), (show CO B A q by bk), (show BE P p r by bk), (show BE Q q r by bk), (show NC B A P by bk), (show NC B A Q by bk)⟩
  exact h13

end Euclid
