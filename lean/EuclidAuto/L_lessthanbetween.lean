import EuclidAuto.Basic
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanbetween» (A B C : 𝕄) (h1 : LT A B A C) (h2 : RA A B C) :
    BE A B C := by
  obtain ⟨M, h3⟩ := id h1
  have h7 : RA A M C := «lemma:ray4» A C M (Or.inr (Or.inr ((show BE A M C by bk)))) (by bk)
  have h8 : RA A C M := «lemma:ray5» A M C h7
  have h9 : RA A C B := «lemma:ray5» A B C h2
  have h10 : M = B := «lemma:layoffunique» A C M B h8 h9 (by bk)
  have h11 : BE A B C := by have hr := (show BE A M C by bk); subst h10; exact hr
  exact h11

end Euclid
