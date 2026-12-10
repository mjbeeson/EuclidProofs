import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:congruencesymmetric» (B C A D : 𝕄) (h1 : EE B C A D) :
    EE A D B C := by
  have h2 : EE B C B C := «cn:congruencereflexive» B C
  have h3 : EE A D B C := «cn:congruencetransitive» B C A D B C h1 h2
  exact h3

end Euclid
