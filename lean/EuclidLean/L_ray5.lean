import EuclidLean.Basic
import EuclidLean.L_ray1
import EuclidLean.L_ray4
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray5» (A B C : 𝕄) (h1 : RA A B C) :
    RA A C B := by
  have h2 : (BE A C B) ∨ (B = C) ∨ (BE A B C) := «lemma:ray1» A B C h1
  have h3 : (BE A B C) ∨ (B = C) ∨ (BE A C B) := Or.elim h2 (fun h => Or.inr (Or.inr (h))) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inl h) h))
  have h4 : NE A C := «lemma:raystrict» A B C h1
  have h5 : RA A C B := «lemma:ray4» A B C h3 h4
  exact h5

end Euclid
