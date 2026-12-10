import EuclidAuto.Basic
import EuclidAuto.L_PGsubtract
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWcancel» (A B C D a b c d P Q R S E F G H e f g h p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW E F G H e f g h p q r s) (h3 : EF A B C D E F G H) (h4 : EF P Q R S p q r s) :
    EF a b c d e f g h := by
  obtain ⟨K, L, M, N, I, J, h5⟩ := id h1
  obtain ⟨T, U, V, W, X, Y, h14⟩ := id h2
  have h23 : EF K L M N p q r s := «axiom:EFtransitive» K L M N P Q R S p q r s (by bk) h4
  have h24 : EF p q r s T U V W := «axiom:EFsymmetric» T U V W p q r s (by bk)
  have h25 : EF K L M N T U V W := «axiom:EFtransitive» K L M N p q r s T U V W h23 h24
  have h26 : EF K I J N E F G H := «axiom:EFtransitive» K I J N A B C D E F G H (by bk) h3
  have h27 : EF E F G H T X Y W := «axiom:EFsymmetric» T X Y W E F G H (by bk)
  have h28 : EF K I J N T X Y W := «axiom:EFtransitive» K I J N E F G H T X Y W h26 h27
  have h29 : EF I L M J X U V Y := «lemma:PGsubtract» K L M N I J T U V W X Y (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h25 h28
  have h30 : EF a b c d I L M J := «axiom:EFsymmetric» I L M J a b c d (by bk)
  have h31 : EF a b c d X U V Y := «axiom:EFtransitive» a b c d I L M J X U V Y h30 h29
  have h32 : EF a b c d e f g h := «axiom:EFtransitive» a b c d X U V Y e f g h h31 (by bk)
  exact h32

end Euclid
