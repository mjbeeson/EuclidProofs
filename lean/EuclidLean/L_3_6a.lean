import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.6a» (A B C D : 𝕄) (h1 : BE A B C) (h2 : BE A C D) :
    BE B C D := by
  have h3 : BE C B A := «axiom:betweennesssymmetry» A B C h1
  have h4 : BE D C A := «axiom:betweennesssymmetry» A C D h2
  have h5 : BE D C B := «axiom:innertransitivity» D C A B h4 h3
  have h6 : BE B C D := «axiom:betweennesssymmetry» D C B h5
  exact h6

end Euclid
