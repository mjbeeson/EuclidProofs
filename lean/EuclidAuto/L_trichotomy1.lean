import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_outerconnectivity
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trichotomy1» (A B C D : 𝕄) (h1 : ¬(LT A B C D)) (h2 : ¬(LT C D A B)) (h3 : NE A B) (h4 : NE C D) :
    EE A B C D := by
  obtain ⟨P, h6⟩ := «lemma:extension» B A A B (by bk) h3
  obtain ⟨E, h11⟩ := «lemma:extension» P A C D (by bk) h4
  have h18 : ¬(BE A B E) := by
    intro h14
    have h16 : LT A B A E := ⟨B, h14, (show EE A B A B by bk)⟩
    have h17 : LT A B C D := «lemma:lessthancongruence» A B A E C D h16 (by bk)
    exact h1 h17
  have h21 : ¬(BE A E B) := by
    intro h19
    have h20 : LT C D A B := ⟨E, h19, (show EE A E C D by bk)⟩
    exact h2 h20
  have h22 : E = B := «lemma:outerconnectivity» P A E B (by bk) (by bk) h21 h18
  have h24 : EE A B A E := by have hr := (show EE A B A B by bk); subst h22; exact hr
  have h26 : EE A B C D := «lemma:congruencetransitive» A B A E C D h24 (by bk)
  exact h26

end Euclid
