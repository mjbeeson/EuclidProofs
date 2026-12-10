import EuclidLean.Basic
import EuclidLean.L_equalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:inequalitysymmetric» (A B : 𝕄) (h1 : NE A B) :
    NE B A := by
  have h4 : NE B A := by
    intro h2
    have h3 : A = B := «lemma:equalitysymmetric» B A h2
    exact h1 h3
  exact h4

end Euclid
