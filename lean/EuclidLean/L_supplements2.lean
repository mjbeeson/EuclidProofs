import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_supplements

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplements2» (A B C P Q R J K L D E F : 𝕄) (h1 : RT A B C P Q R) (h2 : EA A B C J K L) (h3 : RT J K L D E F) :
    (EA P Q R D E F) ∧ (EA D E F P Q R) := by
  obtain ⟨a, b, e, c, d, h4⟩ := id h1
  obtain ⟨j, k, n, l, m, h5⟩ := id h3
  have h6 : SU a b c d e := h4.1
  have h7 : EA A B C a b c := h4.2.1
  have h8 : EA P Q R d b e := h4.2.2
  have h9 : SU j k l m n := h5.1
  have h10 : EA J K L j k l := h5.2.1
  have h11 : EA D E F m k n := h5.2.2
  have h12 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h7
  have h13 : EA a b c J K L := «lemma:equalanglestransitive» a b c A B C J K L h12 h2
  have h14 : EA a b c j k l := «lemma:equalanglestransitive» a b c J K L j k l h13 h10
  have h15 : EA d b e m k n := «lemma:supplements» a b c j k l d e m n h14 h6 h9
  have h16 : EA P Q R m k n := «lemma:equalanglestransitive» P Q R d b e m k n h8 h15
  have h17 : EA m k n D E F := «lemma:equalanglessymmetric» D E F m k n h11
  have h18 : EA P Q R D E F := «lemma:equalanglestransitive» P Q R m k n D E F h16 h17
  have h19 : EA D E F P Q R := «lemma:equalanglessymmetric» P Q R D E F h18
  have h20 : (EA P Q R D E F) ∧ (EA D E F P Q R) := ⟨h18, h19⟩
  exact h20

end Euclid
