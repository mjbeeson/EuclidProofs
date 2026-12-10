import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:RTcongruence» (A B C D E F P Q R : 𝕄) (h1 : RT A B C D E F) (h2 : EA A B C P Q R) :
    RT P Q R D E F := by
  obtain ⟨a, b, e, c, d, h3⟩ := id h1
  have h8 : EA P Q R a b c := «lemma:equalanglestransitive» P Q R A B C a b c (by bk) (by bk)
  have h10 : RT P Q R D E F := ⟨a, b, e, c, d, (show SU a b c d e by bk), h8, (show EA D E F d b e by bk)⟩
  exact h10

end Euclid
