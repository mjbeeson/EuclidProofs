import EuclidLean.Basic
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_parallelcollinear1
import EuclidLean.L_parallelcollinear2
import EuclidLean.L_tarskiparallelflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelcollinear» (A B c d C : 𝕄) (h1 : TP A B c d) (h2 : CO c d C) (h3 : NE C d) :
    TP A B C d := by
  have h4 : NE c d := h1.2.1
  have h5 : (c = d) ∨ (c = C) ∨ (d = C) ∨ (BE d c C) ∨ (BE c d C) ∨ (BE c C d) := h2
  have h35 : TP A B C d := by
    rcases h5 with h7 | h12 | h15 | h20 | h24 | h32
    · have h10 : TP A B C d := by
        have hf : (¬(TP A B C d)) → False := by
          intro h8
          have h9 : NE c d := h4
          exact h9 h7
        exact Classical.byContradiction hf
      exact h10
    · have h13 : TP A B C d := by subst h12; exact h1
      exact h13
    · have h18 : TP A B C d := by
        have hf : (¬(TP A B C d)) → False := by
          intro h16
          have h17 : C = d := «lemma:equalitysymmetric» d C h15
          exact h3 h17
        exact Classical.byContradiction hf
      exact h18
    · have h21 : BE C c d := «axiom:betweennesssymmetry» d c C h20
      have h22 : TP A B C d := «lemma:parallelcollinear1» A B c d C h1 h21
      exact h22
    · have h25 : BE C d c := «axiom:betweennesssymmetry» c d C h24
      have h26 : TP A B d c := («lemma:tarskiparallelflip» A B c d h1).2.1
      have h27 : TP A B C c := «lemma:parallelcollinear1» A B d c C h26 h25
      have h28 : TP A B c C := («lemma:tarskiparallelflip» A B C c h27).2.1
      have h29 : TP A B d C := «lemma:parallelcollinear2» A B c C d h28 h24
      have h30 : TP A B C d := («lemma:tarskiparallelflip» A B d C h29).2.1
      exact h30
    · have h33 : TP A B C d := «lemma:parallelcollinear2» A B c d C h1 h32
      exact h33
  have h36 : TP A B C d := h35
  exact h36

end Euclid
