import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.Prop08
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.27A» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : OS G B C K) (h10 : OS H E F L) (h11 : ES B K C E L F) :
    EA B G C E H F := by
  obtain ⟨R, U, V, W, S, u, v, w, h12⟩ := id h11
  obtain ⟨X, h14⟩ := id h9
  have h17 : TR G B C := (show NC G B C by bk)
  obtain ⟨Y, h18⟩ := id h10
  have h21 : TR H E F := (show NC H E F by bk)
  have h22 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h23 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h24 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h25 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h27 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h22 (by bk)
  have h29 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h23 (by bk)
  have h30 : EA B G C E H F := («proposition:08» G B C H E F h17 h21 h27 h29 (by bk)).1
  exact h30

end Euclid
