import EuclidLean.Basic
import EuclidLean.L_3_6a

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.6c» (A B D C : 𝕄) (h1 : BE A B D) (h2 : BE B C D) :
    BE A B C := by
  have h3 : BE D B A := «axiom:betweennesssymmetry» A B D h1
  have h4 : BE D C B := «axiom:betweennesssymmetry» B C D h2
  have h5 : BE C B A := «lemma:3.6a» D C B A h4 h3
  have h6 : BE A B C := «axiom:betweennesssymmetry» C B A h5
  exact h6

end Euclid
