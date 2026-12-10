import EuclidLean.Basic
import EuclidLean.L_3_5b

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.6b» (A B C D : 𝕄) (h1 : BE A B C) (h2 : BE A C D) :
    BE A B D := by
  have h3 : BE C B A := «axiom:betweennesssymmetry» A B C h1
  have h4 : BE D C A := «axiom:betweennesssymmetry» A C D h2
  have h5 : BE D B A := «lemma:3.5b» D C A B h4 h3
  have h6 : BE A B D := «axiom:betweennesssymmetry» D B A h5
  exact h6

end Euclid
