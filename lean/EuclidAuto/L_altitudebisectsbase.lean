import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extensionunique
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:altitudebisectsbase» (A M B P : 𝕄) (h1 : BE A M B) (h2 : EE A P B P) (h3 : RR A M P) :
    MI A M B := by
  obtain ⟨C, h4⟩ := id h3
  have h12 : RR C M P := ⟨A, (show BE C M A by bk), (show EE C M A M by bk), (show EE C P A P by bk), (show NE M P by bk)⟩
  have h13 : RR P M A := «lemma:8.2» A M P h3
  obtain ⟨Q, h14⟩ := id h13
  have h19 : RR P M C := «lemma:8.2» C M P h12
  have h20 : RA M C B := ⟨A, h1, (show BE A M C by bk)⟩
  have h21 : RR P M B := «lemma:8.3» P M C B h19 h20
  obtain ⟨E, h22⟩ := id h21
  have h31 : EE E M M Q := «lemma:congruencetransitive» E M P M M Q (by bk) (by bk)
  have h35 : Q = E := «lemma:extensionunique» P M Q E (by bk) (by bk) (by bk)
  have h36 : EE P B Q B := by have hr := (show EE P B E B by bk); subst h35; exact hr
  have h38 : EE A P Q B := «lemma:congruencetransitive» A P P B Q B (by bk) h36
  have h39 : EE A Q A P := («lemma:doublereverse» P A Q A (by bk)).1
  have h40 : EE A Q Q B := «lemma:congruencetransitive» A Q A P Q B h39 h38
  have h45 : NC A M P := «lemma:rightangleNC» A M P h3
  have h48 : NC A P M := by
    have hf : (CO A P M) → False := by
      intro h46
      exact nc_co_false h45 (show CO A M P by bk)
    exact nc_of_not_co hf
  have h51 : NE A P := by
    intro h49
    have h50 : CO A P M := Or.inl h49
    exact nc_co_false h48 h50
  have h53 : RA P A A := «lemma:ray4» P A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h61 : NE P B := by
    intro h54
    have h56 : EE A P B B := by subst h54; exact h2
    have h60 : A = P := by
      have hf : (NE A P) → False := by
        intro h57
        have h58 : NE B B := «axiom:nocollapse» A P B B h57 h56
        exact h58 (show B = B by bk)
      exact Classical.byContradiction hf
    exact h51 h60
  have h62 : RA P B B := «lemma:ray4» P B B (Or.inr (Or.inl (show B = B by bk))) h61
  have h64 : RA P M Q := «lemma:ray4» P Q M (Or.inr (Or.inr ((show BE P M Q by bk)))) (by bk)
  have h66 : EA A P M B P M := ⟨A, Q, B, Q, h53, h64, h62, h64, (show EE P A P B by bk), (show EE P Q P Q by bk), (show EE A Q B Q by bk), h48⟩
  have h68 : (EE A M B M) ∧ (EA P A M P B M) ∧ (EA P M A P M B) := «proposition:04» P A P B M M (by bk) (by bk) h66
  have h72 : MI A M B := ⟨h1, (show EE A M M B by bk)⟩
  exact h72

end Euclid
