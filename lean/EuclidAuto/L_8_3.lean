import EuclidAuto.Basic
import EuclidAuto.L_interior5
import EuclidAuto.L_ray1
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.3» (A B C D : 𝕄) (h1 : RR A B C) (h2 : RA B C D) :
    RR A B D := by
  obtain ⟨E, h3⟩ := id h1
  have h11 : (BE B D C) ∨ (C = D) ∨ (BE B C D) := «lemma:ray1» B C D h2
  have h33 : RR A B D := by
    rcases h11 with h13 | h24 | h27
    · have h18 : EE D A D E := «lemma:interior5» B D C B D C A E h13 h13 (by bk) (by bk) (by bk) (by bk)
      have h22 : RR A B D := ⟨E, (show BE A B E by bk), (show EE A B E B by bk), (show EE A D E D by bk), (show NE B D by bk)⟩
      exact h22
    · have h25 : RR A B D := by subst h24; exact h1
      exact h25
    · have h28 : EE A D E D := «axiom:5-line» C D C D B A B E (by bk) (by bk) (by bk) h27 h27 (by bk)
      have h31 : RR A B D := ⟨E, (show BE A B E by bk), (show EE A B E B by bk), h28, (show NE B D by bk)⟩
      exact h31
  exact h33

end Euclid
