import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_supplements
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.2» (A B C : 𝕄) (h1 : RR A B C) :
    RR C B A := by
  obtain ⟨D, h2⟩ := id h1
  obtain ⟨E, h7⟩ := «lemma:extension» C B B C (by bk) (by bk)
  have h14 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h15 : NC A B C := «lemma:rightangleNC» A B C h1
  have h16 : SU A B C C D := ⟨h14, (show BE A B D by bk)⟩
  have h17 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h18 : SU C B A A E := ⟨h17, (show BE C B E by bk)⟩
  have h20 : EA C B D A B E := «lemma:supplements» A B C C B A C D A E (by bk) h16 h18
  have h22 : EE B D B A := («lemma:doublereverse» A B D B (by bk)).1
  have h31 : NC E B A := by
    have hf : (CO E B A) → False := by
      intro h23
      have h24 : CO C B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B E by bk)))))
      have h29 : CO B A C := «lemma:collinear4» E B A C (by bk) (by bk) (by bk)
      exact nc_co_false h15 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h34 : NC A B E := by
    have hf : (CO A B E) → False := by
      intro h32
      exact nc_co_false h31 (show CO E B A by bk)
    exact nc_of_not_co hf
  have h36 : EA C B D E B A := «lemma:equalanglestransitive» C B D A B E E B A h20 (by bk)
  have h37 : (EE C D E A) ∧ (EA B C D B E A) ∧ (EA B D C B A E) := «proposition:04» B C B E D A (by bk) h22 h36
  have h41 : EE A C E A := «lemma:congruencetransitive» A C C D E A (by bk) (by bk)
  have h46 : RR C B A := ⟨E, (show BE C B E by bk), (show EE C B E B by bk), (show EE C A E A by bk), (show NE B A by bk)⟩
  exact h46

end Euclid
