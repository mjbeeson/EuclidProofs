import EuclidLean.Basic
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.13B» (J F P Q K G R S A B : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TI J K A) (h4 : TI J K B) :
    A = B := by
  obtain ⟨M, h5⟩ := id h3
  have h6 : CT J K A := h5.1
  have h7 : ON M J := h5.2.1
  have h8 : IC M K := h5.2.2
  have h9 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h6
  have h10 : ON A J := h9.1
  have h11 : ON A K := h9.2.1
  obtain ⟨v1_X, h12'⟩ := id h4
  have h12 : CT J K B := h12'.1
  have h13 : (ON B J) ∧ (ON B K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h12
  have h14 : ON B J := h13.1
  have h15 : ON B K := h13.2.1
  have h16 : EE F M P Q := «axiom:circle-center-radius» J F P Q M h1 h7
  have h17 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h10
  have h18 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h14
  have h19 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 h11
  have h20 : EE G B R S := «axiom:circle-center-radius» K G R S B h2 h15
  have h21 : EE P Q F A := «lemma:congruencesymmetric» F A P Q h17
  have h22 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h18
  have h23 : EE F M F A := «lemma:congruencetransitive» F M P Q F A h16 h21
  have h24 : EE F A F B := «lemma:congruencetransitive» F A P Q F B h17 h22
  have h25 : EE R S G B := «lemma:congruencesymmetric» G B R S h20
  have h26 : EE G A G B := «lemma:congruencetransitive» G A R S G B h19 h25
  have h27 : NE G A := «lemma:centernotoncircle» K G R S A h2 h11
  have h28 : NE R S := «axiom:nocollapse» G A R S h27 h19
  have h29 : NE F M := «lemma:centernotoncircle» J F P Q M h1 h7
  have h30 : NE M F := «lemma:inequalitysymmetric» F M h29
  have h31 : (M = G) ∨ (LT G M R S) := «lemma:insidecircle» K G R S M h2 h28 h8
  have h47 : NE G F := by
    rcases h31 with h33 | h39
    · have h37 : NE G F := by
        intro h34
        have h35 : M = F := by subst h33; exact h34
        have h36 : NE M F := h30
        exact h36 h35
      exact h37
    · have h45 : NE G F := by
        intro h40
        have h41 : EE G M G A := by subst h40; exact h23
        have h42 : EE G M R S := «lemma:congruencetransitive» G M G A R S h41 h19
        have h43 : LT R S R S := «lemma:lessthancongruence2» G M R S R S h39 h42
        have h44 : ¬(LT R S R S) := «lemma:trichotomy2» R S R S h43
        exact h44 h43
      exact h45
  have h48 : BE G F A := «proposition:III.11» K G R S J F P Q A h2 h1 h3 h47
  have h49 : BE G F B := «proposition:III.11» K G R S J F P Q B h2 h1 h4 h47
  have h50 : A = B := «lemma:extensionunique» G F A B h48 h49 h24
  exact h50

end Euclid
