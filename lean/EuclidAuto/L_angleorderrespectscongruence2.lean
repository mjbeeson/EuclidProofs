import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderrespectscongruence2» (A B C D E F a b c : 𝕄) (h1 : AO A B C D E F) (h2 : EA a b c A B C) :
    AO a b c D E F := by
  obtain ⟨P, Q, R, h3⟩ := id h1
  have h8 : EA a b c D E Q := «lemma:equalanglestransitive» a b c A B C D E Q h2 (by bk)
  have h9 : AO a b c D E F := ⟨P, Q, R, (show BE P Q R by bk), (show RA E D P by bk), (show RA E F R by bk), h8⟩
  exact h9

end Euclid
