import EuclidLean.Basic
import EuclidLean.L_ray5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementsymmetric» (A B C E D : 𝕄) (h1 : SU A B C E D) :
    SU D B E C A := by
  have h2 : (RA B C E) ∧ (BE A B D) := h1
  have h3 : RA B C E := h2.1
  have h4 : BE A B D := h2.2
  have h5 : BE D B A := «axiom:betweennesssymmetry» A B D h4
  have h6 : RA B E C := «lemma:ray5» B C E h3
  have h7 : SU D B E C A := ⟨h6, h5⟩
  exact h7

end Euclid
