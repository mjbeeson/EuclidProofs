import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_8_7
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop05
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16A» (J D P Q A B C : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A D B) (h5 : RR C A B) :
    ¬(ON C J) := by
  have h8 : RA A B D := «lemma:ray4» A D B (Or.inl h4) (by bk)
  have h9 : RR C A D := «lemma:8.3» C A B D h5 h8
  have h10 : RR D A C := «lemma:8.2» C A D h9
  have h11 : NC C A D := «lemma:rightangleNC» C A D h9
  have h13 : TR D A C := (show NC D A C by bk)
  have h14 : ¬(RR D C A) := «lemma:8.7» C A D h9
  have h22 : ¬(ON C J) := by
    intro h15
    have h16 : EE D A D C := «lemma:radiiequal» J D P Q A C h1 h2 h15
    have h17 : IS D A C := ⟨h13, h16⟩
    have h18 : EA D A C D C A := «proposition:05» D A C h17
    have h20 : RR D C A := «lemma:equaltorightisright» D A C D C A h10 (by bk)
    exact (show ¬(RR D C A) by bk) h20
  exact h22

end Euclid
