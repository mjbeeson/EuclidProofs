import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extensionunique
import EuclidAuto.L_interior5
import EuclidAuto.L_linereflectionisometry
import EuclidAuto.L_rightreverse
import EuclidAuto.Prop10
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:10.12» (A B C H : 𝕄) (h1 : RR A B C) (h2 : RR A B H) (h3 : EE B C B H) :
    EE A C A H := by
  obtain ⟨D, h4⟩ := id h1
  obtain ⟨F, h7⟩ := id h2
  have h12 : EE D B F B := «lemma:congruencetransitive» D B A B F B (by bk) (by bk)
  have h13 : EE B F B D := («lemma:doublereverse» D B F B h12).1
  have h14 : F = D := «lemma:extensionunique» A B F D (by bk) (by bk) h13
  have h15 : EE A H D H := by have hr := (show EE A H F H by bk); subst h14; exact hr
  have h78 : EE A C A H := by
    have hor : (C = H) ∨ (NE C H) := Classical.byCases (fun h : C = H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h17 | h21
    · have h19 : EE A C A H := by have hr := (show EE A C A C by bk); subst h17; exact hr
      exact h19
    · obtain ⟨M, h22⟩ := «proposition:10» C H h21
      have h25 : EE C B H B := («lemma:doublereverse» B C B H h3).2
      have h76 : EE A C A H := by
        have hor : (B = M) ∨ (NE B M) := Classical.byCases (fun h : B = M => Or.inl h) (fun h => Or.inr h)
        rcases hor with h27 | h37
        · have h29 : RR C B A := «lemma:8.2» A B C (by bk)
          have h30 : BE C B H := by have hr := (show BE C M H by bk); subst h27; exact hr
          have h32 : EE B C B H := h3
          have h34 : EE C A H A := «lemma:rightreverse» C B A H h29 h30 (by bk)
          exact (show EE A C A H by bk)
        · have h42 : RR C M B := ⟨H, (show BE C M H by bk), (show EE C M H M by bk), (show EE C B H B by bk), (show NE M B by bk)⟩
          have h43 : RR B M C := «lemma:8.2» C M B h42
          have h51 : EE M A M D := «lemma:interior5» C M H C M H A D (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
          have h57 : RR A B M := ⟨D, (show BE A B D by bk), (show EE A B D B by bk), (show EE A M D M by bk), (show NE B M by bk)⟩
          have h62 : RR M B A := «lemma:8.2» A B M h57
          have h64 : EE C A H D := «lemma:linereflectionisometry» B M C A H D (by bk) h62 (by bk) (by bk) (by bk) (by bk)
          have h69 : EE A H D H := «lemma:rightreverse» A B H D (by bk) (by bk) (by bk)
          have h73 : EE C A H A := «lemma:congruencetransitive» C A H D H A (by bk) (by bk)
          exact (show EE A C A H by bk)
      exact h76
  exact h78

end Euclid
