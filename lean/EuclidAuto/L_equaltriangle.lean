import EuclidAuto.Basic
import EuclidAuto.Prop04
import EuclidAuto.Prop07
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equaltriangle» (A B C D : 𝕄) (h1 : TR A B C) (h2 : TR A D C) (h3 : SS B D A C) (h4 : EA B A C D A C) (h5 : EE A B A D) :
    B = D := by
  have h7 : (EE B C D C) ∧ (EA A B C A D C) ∧ (EA A C B A C D) := «proposition:04» A B A D C C h5 (by bk) h4
  have h9 : NC A B C := h1
  have h12 : B = D := «proposition:07» A C B D (by bk) (by bk) (by bk) h3
  exact h12

end Euclid
