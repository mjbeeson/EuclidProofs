import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthancongruence2» (A B C D E F : 𝕄) (h1 : LT A B C D) (h2 : EE A B E F) :
    LT E F C D := by
  obtain ⟨G, h3⟩ := id h1
  have h6 : EE C G E F := «lemma:congruencetransitive» C G A B E F (by bk) h2
  have h7 : LT E F C D := ⟨G, (show BE C G D by bk), h6⟩
  exact h7

end Euclid
