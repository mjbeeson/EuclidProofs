import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:doublesum2» (P Q R A B C : 𝕄) (h1 : DA P Q R A B C) :
    AS A B C A B C P Q R := by
  obtain ⟨X, h2⟩ := id h1
  have h3 : EA P Q X X Q R := h2.1
  have h4 : BE P X R := h2.2.1
  have h5 : EA P Q X A B C := h2.2.2
  have h6 : EA A B C P Q X := «lemma:equalanglessymmetric» P Q X A B C h5
  have h7 : EA A B C X Q R := «lemma:equalanglestransitive» A B C P Q X X Q R h6 h3
  have h8 : (EA A B C P Q X) ∧ (EA A B C X Q R) ∧ (BE P X R) := ⟨h6, h7, h4⟩
  have h9 : AS A B C A B C P Q R := ⟨X, h6, h7, h4⟩
  exact h9

end Euclid
