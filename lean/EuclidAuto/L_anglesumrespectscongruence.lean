import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumrespectscongruence» (A B C D E F P Q R a b c d e f : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA A B C a b c) (h3 : EA D E F d e f) :
    AS a b c d e f P Q R := by
  obtain ⟨X, h4⟩ := id h1
  have h9 : EA a b c P Q X := «lemma:equalanglestransitive» a b c A B C P Q X (by bk) (by bk)
  have h11 : EA d e f X Q R := «lemma:equalanglestransitive» d e f D E F X Q R (by bk) (by bk)
  have h12 : AS a b c d e f P Q R := ⟨X, h9, h11, (show BE P X R by bk)⟩
  exact h12

end Euclid
