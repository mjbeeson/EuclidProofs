import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_supplements
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplements2» (A B C P Q R J K L D E F : 𝕄) (h1 : RT A B C P Q R) (h2 : EA A B C J K L) (h3 : RT J K L D E F) :
    (EA P Q R D E F) ∧ (EA D E F P Q R) := by
  obtain ⟨a, b, e, c, d, h4⟩ := id h1
  obtain ⟨j, k, n, l, m, h5⟩ := id h3
  have h13 : EA a b c J K L := «lemma:equalanglestransitive» a b c A B C J K L (by bk) h2
  have h14 : EA a b c j k l := «lemma:equalanglestransitive» a b c J K L j k l h13 (by bk)
  have h15 : EA d b e m k n := «lemma:supplements» a b c j k l d e m n h14 (by bk) (by bk)
  have h16 : EA P Q R m k n := «lemma:equalanglestransitive» P Q R d b e m k n (by bk) h15
  have h18 : EA P Q R D E F := «lemma:equalanglestransitive» P Q R m k n D E F h16 (by bk)
  exact (show (EA P Q R D E F) ∧ (EA D E F P Q R) by bk)

end Euclid
