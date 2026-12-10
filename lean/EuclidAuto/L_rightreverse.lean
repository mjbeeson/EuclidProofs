import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extensionunique
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightreverse» (A B C D : 𝕄) (h1 : RR A B C) (h2 : BE A B D) (h3 : EE A B B D) :
    EE A C D C := by
  obtain ⟨E, h4⟩ := id h1
  have h9 : EE B D E B := «lemma:congruencetransitive» B D A B E B (by bk) (by bk)
  have h11 : D = E := «lemma:extensionunique» A B D E h2 (by bk) (by bk)
  have h12 : EE A C D C := by have hr := (show EE A C E C by bk); subst h11; exact hr
  exact h12

end Euclid
