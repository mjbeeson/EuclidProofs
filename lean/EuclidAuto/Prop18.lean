import EuclidAuto.Basic
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_ray4
import EuclidAuto.Prop03
import EuclidAuto.Prop05
import EuclidAuto.Prop16
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:18» (A B C : 𝕄) (h1 : TR A B C) (h2 : LT A B A C) :
    AO B C A A B C := by
  have h3 : NC A B C := h1
  have h6 : NE A B := by
    intro h4
    have h5 : CO A B C := Or.inl h4
    exact nc_co_false h3 h5
  have h10 : NE A C := by
    intro h8
    have h9 : CO A B C := Or.inr (Or.inl h8)
    exact nc_co_false h3 h9
  obtain ⟨D, h13⟩ := «proposition:03» A B A C A C h2 (by bk)
  have h22 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h15
      have h17 : CO A D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D C by bk)))))
      have h20 : CO C B A := «lemma:collinear4» D C B A (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h23 : TR B C D := h22
  have h25 : AO D C B B D A := («proposition:16» B C D A h23 (by bk)).2
  have h28 : NE B C := by
    intro h26
    have h27 : CO B C D := Or.inl h26
    exact nc_co_false h22 h27
  have h38 : NC A D B := by
    have hf : (CO A D B) → False := by
      intro h30
      have h31 : CO A D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D C by bk)))))
      have h36 : CO A C B := «lemma:collinear4» D A C B (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h39 : TR A D B := h38
  have h41 : IS A D B := ⟨h39, (show EE A D A B by bk)⟩
  have h42 : EA A D B A B D := «proposition:05» A D B h41
  have h43 : RA C A D := «lemma:ray4» C D A (Or.inl (show BE C D A by bk)) (by bk)
  have h45 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h48 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h46
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h50 : EA A C B D C B := «lemma:equalangleshelper» A C B A C B D B (by bk) h43 h45
  have h51 : AO A C B B D A := «lemma:angleorderrespectscongruence2» D C B B D A A C B h25 h50
  have h53 : AO A C B A D B := «lemma:angleorderrespectscongruence» A C B B D A A D B h51 (by bk)
  have h56 : AO A C B A B D := «lemma:angleorderrespectscongruence» A C B A D B A B D h53 (by bk)
  have h59 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h57
      exact nc_co_false h3 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h61 : AO B C A A B D := «lemma:angleorderrespectscongruence2» A C B A B D B C A h56 (by bk)
  have h64 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h28
  have h65 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h69 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h67
      exact nc_co_false h38 (show CO A D B by bk)
    exact nc_of_not_co hf
  have h71 : AO A B D A B C := ⟨A, D, C, (show BE A D C by bk), h65, h64, (show EA A B D A B D by bk)⟩
  have h72 : AO B C A A B C := «lemma:angleordertransitive» B C A A B D A B C h61 h71
  exact h72

end Euclid
