import EuclidAuto.Basic
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_altitudebisectsbase
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_extension
import EuclidAuto.L_midpointunique
import EuclidAuto.L_rightreverse
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:droppedperpendicularunique» (A M P J : 𝕄) (h1 : RR A M P) (h2 : RR A J P) (h3 : CO A M J) :
    M = J := by
  have h42 : M = J := by
    have hf : (NE M J) → False := by
      intro h4
      obtain ⟨E, h6⟩ := «lemma:extension» M J M J h4 h4
      obtain ⟨F, h9⟩ := «lemma:extension» J M M E (by bk) (by bk)
      have h13 : BE E J F := «lemma:3.7b» E J M F (by bk) (by bk)
      have h15 : BE E M F := «lemma:3.7a» E J M F (by bk) (by bk)
      have h18 : CO J M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE J M F by bk)))))
      have h23 : CO J F A := «lemma:collinear4» M J F A (by bk) (by bk) (by bk)
      have h25 : RR F J P := «lemma:collinearright» A J P F h2 (by bk) (by bk)
      have h26 : CO J M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE J M F by bk)))))
      have h28 : CO M F A := «lemma:collinear4» J M F A h26 (by bk) (by bk)
      have h32 : RR F M P := «lemma:collinearright» A M P F h1 (by bk) (by bk)
      have h34 : RR F M P := «lemma:collinearright» A M P F h1 (by bk) (by bk)
      have h36 : EE F P E P := «lemma:rightreverse» F M P E h34 (by bk) (by bk)
      have h37 : MI F J E := «lemma:altitudebisectsbase» F J E P (by bk) h36 h25
      have h40 : MI F M E := ⟨(show BE F M E by bk), (show EE F M M E by bk)⟩
      have h41 : J = M := «lemma:midpointunique» F J E M h37 h40
      exact (show NE J M by bk) h41
    exact Classical.byContradiction hf
  exact h42

end Euclid
