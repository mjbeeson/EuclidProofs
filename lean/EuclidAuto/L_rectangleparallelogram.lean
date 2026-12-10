import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_collinearright
import EuclidAuto.L_rightangleNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleparallelogram» (A B C D : 𝕄) (h1 : RE A B C D) :
    PG A B C D := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h7 : NC D A B := «lemma:rightangleNC» D A B (by bk)
  have h8 : NC A B C := «lemma:rightangleNC» A B C (by bk)
  have h9 : NC C D A := «lemma:rightangleNC» C D A (by bk)
  obtain ⟨M, h10⟩ := (show CR A C B D by bk)
  have h36 : ¬(ME A B C D) := by
    intro h13
    obtain ⟨P, h14⟩ := id h13
    have h20 : NE A P := by
      intro h17
      have h18 : CO C D A := by have hr := (show CO C D P by bk); subst h17; exact hr
      exact nc_co_false (show NC C D A by bk) h18
    have h25 : NE D P := by
      intro h21
      have h22 : CO A B D := by have hr := (show CO A B P by bk); subst h21; exact hr
      exact nc_co_false (show NC D A B by bk) (show CO D A B by bk)
    have h28 : RR B A D := «lemma:8.2» D A B (by bk)
    have h31 : RR P A D := «lemma:collinearright» B A D P h28 (by bk) (by bk)
    have h33 : RR P D A := «lemma:collinearright» C D A P (by bk) (by bk) (by bk)
    have h34 : RR A D P := «lemma:8.2» P D A h33
    have h35 : ¬(RR P A D) := «lemma:8.7» A D P h34
    exact h35 h31
  have h41 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h43 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h45 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h47 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h51 : PR A B C D := ⟨A, B, D, C, M, (show NE A B by bk), (show NE C D by bk), h41, h43, (show NE A B by bk), h47, h45, (show NE D C by bk), h36, (show BE A M C by bk), (show BE D M B by bk)⟩
  have h77 : ¬(ME A D B C) := by
    intro h52
    obtain ⟨P, h53⟩ := id h52
    have h60 : NE A P := by
      intro h56
      have h57 : CO B C A := by have hr := (show CO B C P by bk); subst h56; exact hr
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    have h65 : NE B P := by
      intro h61
      have h62 : CO A D B := by have hr := (show CO A D P by bk); subst h61; exact hr
      exact nc_co_false (show NC D A B by bk) (show CO D A B by bk)
    have h70 : RR P A B := «lemma:collinearright» D A B P (by bk) (by bk) (by bk)
    have h71 : RR C B A := «lemma:8.2» A B C (by bk)
    have h74 : RR P B A := «lemma:collinearright» C B A P h71 (by bk) (by bk)
    have h75 : RR B A P := «lemma:8.2» P A B h70
    have h76 : ¬(RR P B A) := «lemma:8.7» B A P h75
    exact h76 h74
  have h81 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h82 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h83 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h84 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h89 : PR A D B C := ⟨A, D, B, C, M, (show NE A D by bk), (show NE B C by bk), h81, h82, (show NE A D by bk), h83, h84, (show NE B C by bk), (show ¬(ME A D B C) by bk), (show BE A M C by bk), (show BE B M D by bk)⟩
  have h90 : PG A B C D := ⟨h51, h89⟩
  exact h90

end Euclid
