import EuclidAuto.Basic
import EuclidAuto.L_III_21A
import EuclidAuto.L_III_21B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.21» (J F P Q A B D E : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON D J) (h5 : ON E J) (h6 : SS A E B D) :
    EA B A D B E D := by
  have h14 : EA B A D B E D := by
    have hor : (SS F A B D) ∨ (¬(SS F A B D)) := Classical.byCases (fun h : SS F A B D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h8 | h11
    · have h9 : EA B A D B E D := «lemma:III.21A» J F P Q A B D E h1 h2 h3 h4 h5 h6 h8
      exact h9
    · have h12 : EA B A D B E D := «lemma:III.21B» J F P Q A B D E h1 h2 h3 h4 h5 h6 h11
      exact h12
  exact h14

end Euclid
