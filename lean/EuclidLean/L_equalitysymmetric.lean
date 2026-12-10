import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalitysymmetric» (B A : 𝕄) (h1 : B = A) :
    A = B := by
  have h2 : A = A := «cn:equalityreflexive» A
  have h3 : A = B := «cn:equalitytransitive» A A B h2 h1
  exact h3

end Euclid
