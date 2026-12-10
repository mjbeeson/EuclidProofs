import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.Prop08
import EuclidLean.PropIII_26A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.28A» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : EE B C E F) (h10 : OS G B C K) (h11 : OS H E F L) :
    ES B K C E L F := by
  obtain ⟨X, h12⟩ := id h10
  have h13 : NC B C G := h12.2.2
  have h14 : NC G B C := («lemma:NCorder» B C G h13).2.2.1
  have h15 : TR G B C := h14
  obtain ⟨Y, h16⟩ := id h11
  have h17 : NC E F H := h16.2.2
  have h18 : NC H E F := («lemma:NCorder» E F H h17).2.2.1
  have h19 : TR H E F := h18
  have h20 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h21 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h22 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h23 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h24 : EE P Q H E := «lemma:congruencesymmetric» H E P Q h22
  have h25 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h20 h24
  have h26 : EE P Q H F := «lemma:congruencesymmetric» H F P Q h23
  have h27 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h21 h26
  have h28 : EA B G C E H F := («proposition:08» G B C H E F h15 h19 h25 h27 h9).1
  have h29 : ES B K C E L F := «proposition:III.26A» J G P Q M H B C K E F L h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h28
  exact h29

end Euclid
