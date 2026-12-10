import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWsubstitution» (A B C D a b c d P Q R S E F G H e f g h p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : EF A B C D E F G H) (h3 : EF a b c d e f g h) (h4 : EF P Q R S p q r s) :
    TW E F G H e f g h p q r s := by
  obtain ⟨T, U, V, W, X, Y, h5⟩ := id h1
  have h6 : PG T U V W := h5.1
  have h7 : BE T X U := h5.2.1
  have h8 : BE W Y V := h5.2.2.1
  have h9 : PG T X Y W := h5.2.2.2.1
  have h10 : PG X U V Y := h5.2.2.2.2.1
  have h11 : EF T X Y W A B C D := h5.2.2.2.2.2.1
  have h12 : EF X U V Y a b c d := h5.2.2.2.2.2.2.1
  have h13 : EF T U V W P Q R S := h5.2.2.2.2.2.2.2
  have h14 : EF T X Y W E F G H := «axiom:EFtransitive» T X Y W A B C D E F G H h11 h2
  have h15 : EF X U V Y e f g h := «axiom:EFtransitive» X U V Y a b c d e f g h h12 h3
  have h16 : EF T U V W p q r s := «axiom:EFtransitive» T U V W P Q R S p q r s h13 h4
  have h17 : TW E F G H e f g h p q r s := ⟨T, U, V, W, X, Y, h6, h7, h8, h9, h10, h14, h15, h16⟩
  exact h17

end Euclid
