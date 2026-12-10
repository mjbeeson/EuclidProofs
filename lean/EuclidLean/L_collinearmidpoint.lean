import EuclidLean.Basic
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearmidpoint» (A B M : 𝕄) (h1 : CO A B M) (h2 : NE A B) (h3 : EE A M M B) :
    (BE A M B) ∧ (MI A M B) := by
  have h4 : (A = B) ∨ (A = M) ∨ (B = M) ∨ (BE B A M) ∨ (BE A B M) ∨ (BE A M B) := h1
  have h11 : NE A M := by
    intro h5
    have h6 : M = A := «lemma:equalitysymmetric» A M h5
    have h7 : EE A A A B := by subst h5; exact h3
    have h8 : EE A B A A := «lemma:congruencesymmetric» A A A B h7
    have h9 : NE A A := «axiom:nocollapse» A B A A h2 h8
    have h10 : A = A := «cn:equalityreflexive» A
    exact h9 h10
  have h17 : NE B M := by
    intro h12
    have h13 : M = B := «lemma:equalitysymmetric» B M h12
    have h14 : EE A B B B := by subst h12; exact h3
    have h15 : NE B B := «axiom:nocollapse» A B B B h2 h14
    have h16 : B = B := «cn:equalityreflexive» B
    exact h15 h16
  have h22 : ¬(BE B A M) := by
    intro h18
    have h19 : BE M A B := «axiom:betweennesssymmetry» B A M h18
    have h20 : EE M A M B := («lemma:congruenceflip» A M M B h3).2.1
    have h21 : ¬(EE M A M B) := «lemma:partnotequalwhole» M A B h19
    exact h21 h20
  have h28 : ¬(BE A B M) := by
    intro h23
    have h24 : BE M B A := «axiom:betweennesssymmetry» A B M h23
    have h25 : EE M A M B := («lemma:congruenceflip» A M M B h3).2.1
    have h26 : EE M B M A := «lemma:congruencesymmetric» M A M B h25
    have h27 : ¬(EE M B M A) := «lemma:partnotequalwhole» M B A h24
    exact h27 h26
  have h57 : BE A M B := by
    rcases h4 with h30 | h35 | h40 | h45 | h50 | h55
    · have h33 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h31
          have h32 : NE A B := h2
          exact h32 h30
        exact Classical.byContradiction hf
      exact h33
    · have h38 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h36
          have h37 : NE A M := h11
          exact h37 h35
        exact Classical.byContradiction hf
      exact h38
    · have h43 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h41
          have h42 : NE B M := h17
          exact h42 h40
        exact Classical.byContradiction hf
      exact h43
    · have h48 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h46
          have h47 : ¬(BE B A M) := h22
          exact h47 h45
        exact Classical.byContradiction hf
      exact h48
    · have h53 : BE A M B := by
        have hf : (¬(BE A M B)) → False := by
          intro h51
          have h52 : ¬(BE A B M) := h28
          exact h52 h50
        exact Classical.byContradiction hf
      exact h53
    · exact h55
  have h58 : MI A M B := ⟨h57, h3⟩
  have h59 : (BE A M B) ∧ (MI A M B) := ⟨h57, h58⟩
  exact h59

end Euclid
