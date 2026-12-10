import EuclidLean.Basic
import EuclidLean.L_TGsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTorder» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT C D A B E F G H := by
  obtain ⟨J, h2⟩ := id h1
  have h3 : BE E F J := h2.1
  have h4 : EE F J G H := h2.2.1
  have h5 : TG A B C D E J := h2.2.2
  have h6 : TG C D A B E J := «lemma:TGsymmetric» A B C D E J h5
  have h7 : TT C D A B E F G H := ⟨J, h3, h4, h6⟩
  exact h7

end Euclid
