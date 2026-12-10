import EuclidLean.Basic
import EuclidLean.L_congruencesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:extensionunique» (A B E F : 𝕄) (h1 : BE A B E) (h2 : BE A B F) (h3 : EE B E B F) :
    E = F := by
  have h4 : EE B E B E := «cn:congruencereflexive» B E
  have h5 : EE B F B E := «lemma:congruencesymmetric» B E B F h3
  have h6 : EE A E A E := «cn:congruencereflexive» A E
  have h7 : EE A B A B := «cn:congruencereflexive» A B
  have h8 : EE B E B F := «lemma:congruencesymmetric» B F B E h5
  have h9 : EE E E E F := «axiom:5-line» B E B F A E A E h8 h6 h4 h1 h2 h7
  have h10 : EE E F E E := «lemma:congruencesymmetric» E E E F h9
  have h14 : E = F := by
    have hf : (NE E F) → False := by
      intro h11
      have h12 : NE E E := «axiom:nocollapse» E F E E h11 h10
      have h13 : E = E := «cn:equalityreflexive» E
      exact h12 h13
    exact Classical.byContradiction hf
  exact h14

end Euclid
