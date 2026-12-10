import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.PropIII_12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.13A» (J F P Q K G R S A B : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TX J K A) (h4 : TX J K B) :
    A = B := by
  obtain ⟨M, p, q, N, r, s, h5⟩ := id h3
  have h6 : CT J K A := h5.1
  have h7 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h6
  have h8 : ON A J := h7.1
  obtain ⟨v1_U, v2_V, v3_W, v4_u, v5_v, v6_w, h9'⟩ := id h4
  have h9 : CT J K B := h9'.1
  have h10 : (ON B J) ∧ (ON B K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h9
  have h11 : ON B J := h10.1
  have h12 : BE F A G := «proposition:III.12» J F P Q K G R S A h1 h2 h3
  have h13 : BE F B G := «proposition:III.12» J F P Q K G R S B h1 h2 h4
  have h14 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h8
  have h15 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h11
  have h16 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h15
  have h17 : EE F A F B := «lemma:congruencetransitive» F A P Q F B h14 h16
  have h18 : NE F G := («lemma:betweennotequal» F B G h13).2.2
  have h19 : RA F G A := «lemma:ray4» F A G (Or.inl h12) h18
  have h20 : RA F G B := «lemma:ray4» F B G (Or.inl h13) h18
  have h21 : A = B := «lemma:layoffunique» F G A B h19 h20 h17
  exact h21

end Euclid
