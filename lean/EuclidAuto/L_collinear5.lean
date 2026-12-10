import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinear5» (A B C D E : 𝕄) (h1 : NE A B) (h2 : CO A B C) (h3 : CO A B D) (h4 : CO A B E) :
    CO C D E := by
  have h5 : CO B C D := «lemma:collinear4» A B C D h2 h3 h1
  have h6 : CO B C E := «lemma:collinear4» A B C E h2 h4 h1
  have h15 : CO C D E := by
    have hor : (NE B C) ∨ (B = C) := Classical.byCases (fun h : NE B C => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h8 | h11
    · have h9 : CO C D E := «lemma:collinear4» B C D E h5 h6 h8
      exact h9
    · have h12 : CO B D E := «lemma:collinear4» A B D E h3 h4 h1
      have h13 : CO C D E := by subst h11; exact h12
      exact h13
  exact h15

end Euclid
