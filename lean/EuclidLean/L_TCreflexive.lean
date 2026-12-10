import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TCreflexive» (A B C : 𝕄) (h1 : TR A B C) :
    TC A B C A B C := by
  have h2 : EE A B A B := «cn:congruencereflexive» A B
  have h3 : EE B C B C := «cn:congruencereflexive» B C
  have h4 : EE A C A C := «cn:congruencereflexive» A C
  have h5 : TC A B C A B C := ⟨h2, h3, h4, h1⟩
  exact h5

end Euclid
