import EuclidLean.Basic
import EuclidLean.L_PGsubtract

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWcancel» (A B C D a b c d P Q R S E F G H e f g h p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW E F G H e f g h p q r s) (h3 : EF A B C D E F G H) (h4 : EF P Q R S p q r s) :
    EF a b c d e f g h := by
  obtain ⟨K, L, M, N, I, J, h5⟩ := id h1
  have h6 : PG K L M N := h5.1
  have h7 : BE K I L := h5.2.1
  have h8 : BE N J M := h5.2.2.1
  have h9 : PG K I J N := h5.2.2.2.1
  have h10 : PG I L M J := h5.2.2.2.2.1
  have h11 : EF K I J N A B C D := h5.2.2.2.2.2.1
  have h12 : EF I L M J a b c d := h5.2.2.2.2.2.2.1
  have h13 : EF K L M N P Q R S := h5.2.2.2.2.2.2.2
  obtain ⟨T, U, V, W, X, Y, h14⟩ := id h2
  have h15 : PG T U V W := h14.1
  have h16 : BE T X U := h14.2.1
  have h17 : BE W Y V := h14.2.2.1
  have h18 : PG T X Y W := h14.2.2.2.1
  have h19 : PG X U V Y := h14.2.2.2.2.1
  have h20 : EF T X Y W E F G H := h14.2.2.2.2.2.1
  have h21 : EF X U V Y e f g h := h14.2.2.2.2.2.2.1
  have h22 : EF T U V W p q r s := h14.2.2.2.2.2.2.2
  have h23 : EF K L M N p q r s := «axiom:EFtransitive» K L M N P Q R S p q r s h13 h4
  have h24 : EF p q r s T U V W := «axiom:EFsymmetric» T U V W p q r s h22
  have h25 : EF K L M N T U V W := «axiom:EFtransitive» K L M N p q r s T U V W h23 h24
  have h26 : EF K I J N E F G H := «axiom:EFtransitive» K I J N A B C D E F G H h11 h3
  have h27 : EF E F G H T X Y W := «axiom:EFsymmetric» T X Y W E F G H h20
  have h28 : EF K I J N T X Y W := «axiom:EFtransitive» K I J N E F G H T X Y W h26 h27
  have h29 : EF I L M J X U V Y := «lemma:PGsubtract» K L M N I J T U V W X Y h6 h7 h8 h9 h10 h15 h16 h17 h18 h19 h25 h28
  have h30 : EF a b c d I L M J := «axiom:EFsymmetric» I L M J a b c d h12
  have h31 : EF a b c d X U V Y := «axiom:EFtransitive» a b c d I L M J X U V Y h30 h29
  have h32 : EF a b c d e f g h := «axiom:EFtransitive» a b c d X U V Y e f g h h31 h21
  exact h32

end Euclid
