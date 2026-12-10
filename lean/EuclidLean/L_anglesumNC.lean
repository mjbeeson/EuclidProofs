import EuclidLean.Basic
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_equalanglesNC

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumNC» (A B C D E F P Q R : 𝕄) (h1 : AS A B C D E F P Q R) :
    NC P Q R := by
  obtain ⟨X, h2⟩ := id h1
  have h3 : EA A B C P Q X := h2.1
  have h4 : EA D E F X Q R := h2.2.1
  have h5 : BE P X R := h2.2.2
  have h6 : NC P Q X := «lemma:equalanglesNC» A B C P Q X h3
  have h7 : NC P X Q := («lemma:NCorder» P Q X h6).2.2.2.1
  have h8 : CO P X R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h9 : P = P := «cn:equalityreflexive» P
  have h10 : CO P X P := Or.inr (Or.inl h9)
  have h11 : NE P R := («lemma:betweennotequal» P X R h5).2.2
  have h12 : NC P R Q := «lemma:NChelper» P X Q P R h7 h10 h8 h11
  have h13 : NC P Q R := («lemma:NCorder» P R Q h12).2.2.2.1
  exact h13

end Euclid
