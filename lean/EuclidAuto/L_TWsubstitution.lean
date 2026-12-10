import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWsubstitution» (A B C D a b c d P Q R S E F G H e f g h p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : EF A B C D E F G H) (h3 : EF a b c d e f g h) (h4 : EF P Q R S p q r s) :
    TW E F G H e f g h p q r s := by
  obtain ⟨T, U, V, W, X, Y, h5⟩ := id h1
  have h14 : EF T X Y W E F G H := «axiom:EFtransitive» T X Y W A B C D E F G H (by bk) h2
  have h15 : EF X U V Y e f g h := «axiom:EFtransitive» X U V Y a b c d e f g h (by bk) h3
  have h16 : EF T U V W p q r s := «axiom:EFtransitive» T U V W P Q R S p q r s (by bk) h4
  have h17 : TW E F G H e f g h p q r s := ⟨T, U, V, W, X, Y, (show PG T U V W by bk), (show BE T X U by bk), (show BE W Y V by bk), (show PG T X Y W by bk), (show PG X U V Y by bk), h14, h15, h16⟩
  exact h17

end Euclid
