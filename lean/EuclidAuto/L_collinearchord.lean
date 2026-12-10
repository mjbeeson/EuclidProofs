import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_oncircle
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearchord» (J E P Q A D G : 𝕄) (h1 : CI J E P Q) (h2 : NE P Q) (h3 : ON A J) (h4 : ON D J) (h5 : ON G J) (h6 : NE A D) (h7 : CO A D G) :
    (G = A) ∨ (G = D) := by
  have h10 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h11 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h12 : EE E A P Q := «lemma:oncircle» J E P Q A h1 h2 h3
  have h13 : EE E D P Q := «lemma:oncircle» J E P Q D h1 h2 h4
  have h14 : EE E G P Q := «lemma:oncircle» J E P Q G h1 h2 h5
  have h16 : EE E D E A := «lemma:congruencetransitive» E D P Q E A h13 (by bk)
  have h17 : EE E G E A := «lemma:congruencetransitive» E G P Q E A h14 (by bk)
  have h20 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h3
  have h22 : NE E D := «lemma:centernotoncircle» J E P Q D h1 h4
  have h23 : NE E G := «lemma:centernotoncircle» J E P Q G h1 h5
  have h32 : (G = A) ∨ (G = D) := by
    have hf : (¬((G = A) ∨ (G = D))) → False := by
      intro h24
      have h25 : (NE G A) ∧ (NE G D) := ⟨fun h => h24 (Or.inl h), fun h => h24 (Or.inr (h))⟩
      have h30 : NC A D G := «lemma:circleNC» E A D G (by bk) (by bk) (by bk) h6 (by bk) (by bk)
      exact nc_co_false h30 (show CO A D G by bk)
    exact Classical.byContradiction hf
  exact h32

end Euclid
