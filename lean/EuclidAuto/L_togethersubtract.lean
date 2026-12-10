import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_collinear4
import EuclidAuto.L_lessthanbetween2
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:togethersubtract» (E F C D : 𝕄) (h1 : TG E F F C E C) (h2 : EE E C E D) (h3 : BE E F D) :
    LT F D F C := by
  obtain ⟨P, h4⟩ := id h1
  have h8 : LT E D E P := «lemma:lessthancongruence2» E C E P E D (by bk) h2
  have h9 : BE E D P := «lemma:lessthanbetween2» E D P F h8 h3 (by bk)
  have h11 : CO E F P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F P by bk)))))
  have h12 : CO E F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h16 : NE P D := by
    intro h13
    have h14 : LT E D E D := by subst h13; exact h8
    have h15 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h14
    exact h15 h14
  have h17 : CO F P D := «lemma:collinear4» E F P D h11 h12 (by bk)
  have h18 : (F = P) ∨ (F = D) ∨ (P = D) ∨ (BE P F D) ∨ (BE F P D) ∨ (BE F D P) := h17
  have h21 : BE F D P := «lemma:3.6a» E F D P h3 h9
  have h24 : LT F D F P := ⟨D, h21, (show EE F D F D by bk)⟩
  have h25 : LT F D F C := «lemma:lessthancongruence» F D F P F C h24 (by bk)
  exact h25

end Euclid
