import EuclidAuto.Basic
import EuclidAuto.L_TGflip
import EuclidAuto.L_TGsymmetric
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTflip» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT B A D C E F G H := by
  obtain ⟨J, h2⟩ := id h1
  have h6 : TG B A C D E J := («lemma:TGflip» A B C D E J (by bk)).1
  have h7 : TG C D B A E J := «lemma:TGsymmetric» B A C D E J h6
  have h8 : TG D C B A E J := («lemma:TGflip» C D B A E J h7).1
  have h9 : TG B A D C E J := «lemma:TGsymmetric» D C B A E J h8
  have h10 : TT B A D C E F G H := ⟨J, (show BE E F J by bk), (show EE F J G H by bk), h9⟩
  exact h10

end Euclid
