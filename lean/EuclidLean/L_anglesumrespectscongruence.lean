import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumrespectscongruence» (A B C D E F P Q R a b c d e f : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA A B C a b c) (h3 : EA D E F d e f) :
    AS a b c d e f P Q R := by
  obtain ⟨X, h4⟩ := id h1
  have h5 : EA A B C P Q X := h4.1
  have h6 : EA D E F X Q R := h4.2.1
  have h7 : BE P X R := h4.2.2
  have h8 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h2
  have h9 : EA a b c P Q X := «lemma:equalanglestransitive» a b c A B C P Q X h8 h5
  have h10 : EA d e f D E F := «lemma:equalanglessymmetric» D E F d e f h3
  have h11 : EA d e f X Q R := «lemma:equalanglestransitive» d e f D E F X Q R h10 h6
  have h12 : AS a b c d e f P Q R := ⟨X, h9, h11, h7⟩
  exact h12

end Euclid
