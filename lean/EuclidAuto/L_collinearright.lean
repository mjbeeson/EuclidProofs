import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearright» (A B D C : 𝕄) (h1 : RR A B D) (h2 : CO A B C) (h3 : NE C B) :
    RR C B D := by
  have h4 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h2
  have h5 : NC A B D := «lemma:rightangleNC» A B D h1
  have h11 : NE A B := by
    intro h6
    have h7 : NC A A D := by subst h6; exact h5
    have h9 : CO D A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
    exact nc_co_false h7 (show CO A A D by bk)
  have h12 : RR D B A := «lemma:8.2» A B D h1
  have h59 : RR D B C := by
    rcases h4 with h14 | h19 | h22 | h28 | h33 | h50
    · have h17 : RR D B C := by
        have hf : (¬(RR D B C)) → False := by
          intro h15
          have h16 : CO A B D := Or.inl h14
          exact nc_co_false h5 h16
        exact Classical.byContradiction hf
      exact h17
    · have h20 : RR D B C := by subst h19; exact h12
      exact h20
    · have h26 : RR D B C := by
        have hf : (¬(RR D B C)) → False := by
          intro h23
          exact (show NE C B by bk) (show C = B by bk)
        exact Classical.byContradiction hf
      exact h26
    · have h30 : RA B A C := «lemma:ray4» B C A (Or.inr (Or.inr (h28))) (by bk)
      have h31 : RR D B C := «lemma:8.3» D B A C h12 h30
      exact h31
    · obtain ⟨E, h34⟩ := id h1
      have h43 : RR E B D := ⟨A, (show BE E B A by bk), (show EE E B A B by bk), (show EE E D A D by bk), (show NE B D by bk)⟩
      have h44 : RR D B E := «lemma:8.2» E B D h43
      have h47 : RA B E C := ⟨A, h33, (show BE A B E by bk)⟩
      have h48 : RR D B C := «lemma:8.3» D B E C h44 h47
      exact h48
    · have h54 : RA B C A := «lemma:ray4» B A C (Or.inr (Or.inr ((show BE B C A by bk)))) (by bk)
      have h55 : RR D B A := «lemma:8.2» A B D h1
      have h56 : RA B A C := «lemma:ray5» B C A h54
      have h57 : RR D B C := «lemma:8.3» D B A C h55 h56
      exact h57
  have h60 : RR C B D := «lemma:8.2» D B C h59
  exact h60

end Euclid
