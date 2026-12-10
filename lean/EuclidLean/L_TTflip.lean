import EuclidLean.Basic
import EuclidLean.L_TGflip
import EuclidLean.L_TGsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTflip» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT B A D C E F G H := by
  obtain ⟨J, h2⟩ := id h1
  have h3 : BE E F J := h2.1
  have h4 : EE F J G H := h2.2.1
  have h5 : TG A B C D E J := h2.2.2
  have h6 : TG B A C D E J := («lemma:TGflip» A B C D E J h5).1
  have h7 : TG C D B A E J := «lemma:TGsymmetric» B A C D E J h6
  have h8 : TG D C B A E J := («lemma:TGflip» C D B A E J h7).1
  have h9 : TG B A D C E J := «lemma:TGsymmetric» D C B A E J h8
  have h10 : TT B A D C E F G H := ⟨J, h3, h4, h9⟩
  exact h10

end Euclid
