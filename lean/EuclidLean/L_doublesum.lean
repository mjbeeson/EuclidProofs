import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:doublesum» (A B C P Q R : 𝕄) (h1 : AS A B C A B C P Q R) :
    DA P Q R A B C := by
  obtain ⟨X, h2⟩ := id h1
  have h3 : EA A B C P Q X := h2.1
  have h4 : EA A B C X Q R := h2.2.1
  have h5 : BE P X R := h2.2.2
  have h6 : EA P Q X A B C := «lemma:equalanglessymmetric» A B C P Q X h3
  have h7 : EA P Q X X Q R := «lemma:equalanglestransitive» P Q X A B C X Q R h6 h4
  have h8 : (EA P Q X X Q R) ∧ (BE P X R) ∧ (EA P Q X A B C) := ⟨h7, h5, h6⟩
  have h9 : DA P Q R A B C := ⟨X, h7, h5, h6⟩
  exact h9

end Euclid
