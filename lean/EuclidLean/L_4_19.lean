import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_interior5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:4.19» (A D B C : 𝕄) (h1 : BE A D B) (h2 : EE A C A D) (h3 : EE B D B C) :
    C = D := by
  have h4 : EE A D A D := «cn:congruencereflexive» A D
  have h5 : EE D B D B := «cn:congruencereflexive» D B
  have h6 : EE B C B D := «lemma:congruencesymmetric» B D B C h3
  have h7 : EE A C A D := h2
  have h8 : EE D C D D := «lemma:interior5» A D B A D B C D h1 h1 h4 h5 h7 h6
  have h12 : D = C := by
    have hf : (NE D C) → False := by
      intro h9
      have h10 : NE D D := «axiom:nocollapse» D C D D h9 h8
      have h11 : D = D := «cn:equalityreflexive» D
      exact h10 h11
    exact Classical.byContradiction hf
  have h13 : C = D := «lemma:equalitysymmetric» D C h12
  exact h13

end Euclid
