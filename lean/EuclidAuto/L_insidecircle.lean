import EuclidAuto.Basic
import EuclidAuto.L_centerunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_radiusunique
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insidecircle» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : IC A J) :
    (A = E) ∨ (LT E A P Q) := by
  obtain ⟨C, S, T, h4⟩ := id h3
  have h7 : E = C := «lemma:centerunique» J E P Q C S T h1 (by bk)
  have h27 : (A = E) ∨ (LT E A P Q) := by
    rcases (show (A = C) ∨ (LT C A S T) by bk) with h10 | h14
    · have h11 : A = E := by subst h7; exact h10
      exact (show (A = E) ∨ (LT E A P Q) by bk)
    · have h15 : LT E A S T := by subst h7; exact h14
      have h16 : LT E A S T := by subst h7; exact h14
      have h22 : NE S T := by
        intro h17
        have h18 : LT C A T T := by subst h17; exact h14
        obtain ⟨R, h19⟩ := id h18
        have h21 : ¬(BE T R T) := «axiom:betweennessidentity» T R
        exact h21 (show BE T R T by bk)
      have h23 : EE S T P Q := «lemma:radiusunique» S T P Q J C E h22 h2 (by bk) h1
      have h24 : LT E A P Q := «lemma:lessthancongruence» E A S T P Q h16 h23
      exact (show (A = E) ∨ (LT E A P Q) by bk)
  exact h27

end Euclid
