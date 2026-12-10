import EuclidAuto.Basic
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearmidpoint» (A B M : 𝕄) (h1 : CO A B M) (h2 : NE A B) (h3 : EE A M M B) :
    (BE A M B) ∧ (MI A M B) := by
  have h4 : (A = B) ∨ (A = M) ∨ (B = M) ∨ (BE B A M) ∨ (BE A B M) ∨ (BE A M B) := h1
  have h11 : NE A M := by
    intro h5
    have h7 : EE A A A B := by subst h5; exact h3
    have h9 : NE A A := «axiom:nocollapse» A B A A h2 (by bk)
    exact h9 (show A = A by bk)
  have h17 : NE B M := by
    intro h12
    have h14 : EE A B B B := by subst h12; exact h3
    have h15 : NE B B := «axiom:nocollapse» A B B B h2 h14
    exact h15 (show B = B by bk)
  have h22 : ¬(BE B A M) := by
    intro h18
    have h21 : ¬(EE M A M B) := «lemma:partnotequalwhole» M A B (by bk)
    exact h21 (show EE M A M B by bk)
  have h28 : ¬(BE A B M) := by
    intro h23
    have h27 : ¬(EE M B M A) := «lemma:partnotequalwhole» M B A (by bk)
    exact h27 (show EE M B M A by bk)
  have h57 : BE A M B := by
    rcases h4 with h30 | h35 | h40 | h45 | h50 | h55
    · have h33 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h31
          exact (show NE A B by bk) h30
        exact Classical.byContradiction hf
      exact h33
    · have h38 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h36
          exact (show NE A M by bk) h35
        exact Classical.byContradiction hf
      exact h38
    · have h43 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h41
          exact (show NE B M by bk) h40
        exact Classical.byContradiction hf
      exact h43
    · have h48 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h46
          exact (show ¬(BE B A M) by bk) h45
        exact Classical.byContradiction hf
      exact h48
    · have h53 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h51
          exact (show ¬(BE A B M) by bk) h50
        exact Classical.byContradiction hf
      exact h53
    · exact h55
  have h58 : MI A M B := ⟨h57, h3⟩
  exact (show (BE A M B) ∧ (MI A M B) by bk)

end Euclid
