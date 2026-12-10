import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extensionunique
import EuclidAuto.L_insidecircle
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_trichotomy2
import EuclidAuto.PropIII_11
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.13B» (J F P Q K G R S A B : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TI J K A) (h4 : TI J K B) :
    A = B := by
  obtain ⟨M, h5⟩ := id h3
  have h9 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := (show CT J K A by bk)
  obtain ⟨v1_X, h12'⟩ := id h4
  have h12 : CT J K B := h12'.1
  have h13 : (ON B J) ∧ (ON B K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h12
  have h16 : EE F M P Q := «axiom:circle-center-radius» J F P Q M h1 (by bk)
  have h17 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 (by bk)
  have h18 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 (by bk)
  have h19 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 (by bk)
  have h20 : EE G B R S := «axiom:circle-center-radius» K G R S B h2 (by bk)
  have h23 : EE F M F A := «lemma:congruencetransitive» F M P Q F A h16 (by bk)
  have h24 : EE F A F B := «lemma:congruencetransitive» F A P Q F B h17 (by bk)
  have h26 : EE G A G B := «lemma:congruencetransitive» G A R S G B h19 (by bk)
  have h27 : NE G A := «lemma:centernotoncircle» K G R S A h2 (by bk)
  have h28 : NE R S := «axiom:nocollapse» G A R S h27 h19
  have h29 : NE F M := «lemma:centernotoncircle» J F P Q M h1 (by bk)
  have h31 : (M = G) ∨ (LT G M R S) := «lemma:insidecircle» K G R S M h2 h28 (by bk)
  have h47 : NE G F := by
    rcases h31 with h33 | h39
    · have h37 : NE G F := by
        intro h34
        have h35 : M = F := by subst h33; exact h34
        exact (show NE M F by bk) h35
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
