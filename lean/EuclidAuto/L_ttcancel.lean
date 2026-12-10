import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthanadditive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_trichotomy1
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ttcancel» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) (h2 : EE C D G H) :
    LT E F A B := by
  obtain ⟨X, h3⟩ := id h1
  obtain ⟨Y, h7⟩ := (show TG A B C D E X by bk)
  have h12 : EE F X C D := «lemma:congruencetransitive» F X G H C D (by bk) (by bk)
  have h14 : EE B Y F X := «lemma:congruencetransitive» B Y C D F X (by bk) (by bk)
  have h27 : LT E F A B := by
    have hf : (¬(LT E F A B)) → False := by
      intro h17
      have h21 : ¬(LT A B E F) := by
        intro h18
        have h19 : LT A Y E X := «lemma:lessthanadditive» A B E F Y X h18 (by bk) (by bk) h14
        have h20 : ¬(LT A Y E X) := «lemma:trichotomy2» E X A Y (by bk)
        exact h20 h19
      have h22 : EE E F A B := «lemma:trichotomy1» E F A B h17 h21 (by bk) (by bk)
      have h24 : EE A Y E X := «cn:sumofparts» A B E F Y X (by bk) h14 (by bk) (by bk)
      have h25 : LT E X E X := «lemma:lessthancongruence» E X A Y E X (by bk) h24
      have h26 : ¬(LT E X E X) := «lemma:trichotomy2» E X E X h25
      exact h26 h25
    exact Classical.byContradiction hf
  exact h27

end Euclid
