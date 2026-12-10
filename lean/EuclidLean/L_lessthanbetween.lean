import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.L_ray5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanbetween» (A B C : 𝕄) (h1 : LT A B A C) (h2 : RA A B C) :
    BE A B C := by
  obtain ⟨M, h3⟩ := id h1
  have h4 : BE A M C := h3.1
  have h5 : EE A M A B := h3.2
  have h6 : NE A M := («lemma:betweennotequal» A M C h4).2.1
  have h7 : RA A M C := «lemma:ray4» A C M (Or.inr (Or.inr (h4))) h6
  have h8 : RA A C M := «lemma:ray5» A M C h7
  have h9 : RA A C B := «lemma:ray5» A B C h2
  have h10 : M = B := «lemma:layoffunique» A C M B h8 h9 h5
  have h11 : BE A B C := by subst h10; exact h4
  exact h11

end Euclid
