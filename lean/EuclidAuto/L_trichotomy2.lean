import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trichotomy2» (A B C D : 𝕄) (h1 : LT A B C D) :
    ¬(LT C D A B) := by
  obtain ⟨E, h2⟩ := id h1
  have h13 : ¬(LT C D A B) := by
    intro h6
    have h7 : LT C D C E := «lemma:lessthancongruence» C D A B C E h6 (by bk)
    obtain ⟨F, h8⟩ := id h7
    have h10 : BE C F D := «lemma:3.6b» C F E D (by bk) (by bk)
    have h11 : ¬(EE C F C D) := «lemma:partnotequalwhole» C F D h10
    exact h11 (show EE C F C D by bk)
  exact h13

end Euclid
