import EuclidAuto.Basic
import EuclidAuto.L_TGsymmetric
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTorder» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT C D A B E F G H := by
  obtain ⟨J, h2⟩ := id h1
  have h6 : TG C D A B E J := «lemma:TGsymmetric» A B C D E J (by bk)
  have h7 : TT C D A B E F G H := ⟨J, (show BE E F J by bk), (show EE F J G H by bk), h6⟩
  exact h7

end Euclid
