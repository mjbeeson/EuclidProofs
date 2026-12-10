import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sumofequalsisdouble» (A B C a b c P Q R : 𝕄) (h1 : EA A B C a b c) (h2 : AS A B C a b c P Q R) :
    DA P Q R A B C := by
  obtain ⟨X, h3⟩ := id h2
  have h4 : EA A B C P Q X := h3.1
  have h5 : EA a b c X Q R := h3.2.1
  have h6 : BE P X R := h3.2.2
  have h7 : EA P Q X A B C := «lemma:equalanglessymmetric» A B C P Q X h4
  have h8 : EA P Q X A B C := «lemma:equalanglessymmetric» A B C P Q X h4
  have h9 : EA P Q X a b c := «lemma:equalanglestransitive» P Q X A B C a b c h8 h1
  have h10 : EA P Q X X Q R := «lemma:equalanglestransitive» P Q X a b c X Q R h9 h5
  have h11 : (EA P Q X X Q R) ∧ (BE P X R) ∧ (EA P Q X A B C) := ⟨h10, h6, h7⟩
  have h12 : DA P Q R A B C := ⟨X, h10, h6, h8⟩
  exact h12

end Euclid
