import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinear4
import EuclidAuto.L_doublereverse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop16
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:legsmallerhypotenuse» (A B C : 𝕄) (h1 : RR A B C) :
    (LT A B A C) ∧ (LT B C A C) := by
  have h2 : RR C B A := «lemma:8.2» A B C h1
  obtain ⟨D, h3⟩ := id h2
  have h8 : NC A B C := «lemma:rightangleNC» A B C h1
  have h9 : TR A B C := h8
  have h12 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h10
      exact nc_co_false h8 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h13 : TR A C B := h12
  have h14 : (AO C A B A B D) ∧ (AO B C A A B D) := «proposition:16» A C B D h13 (by bk)
  have h21 : NE B C := by
    intro h19
    have h20 : CO A B C := Or.inr (Or.inr (Or.inl h19))
    exact nc_co_false h8 h20
  have h23 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h24 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h21
  have h25 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h27 : EE B D B C := («lemma:doublereverse» C B D B (by bk)).1
  have h28 : EE A D A C := («lemma:doublereverse» C A D A (by bk)).1
  have h38 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h29
      have h30 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B D by bk)))))
      have h35 : CO B C A := «lemma:collinear4» D B C A (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  have h39 : EA A B D A B C := ⟨A, D, A, C, h23, h25, h23, h24, (show EE B A B A by bk), h27, h28, h38⟩
  have h42 : AO B C A A B C := «lemma:angleorderrespectscongruence» B C A A B D A B C (by bk) (by bk)
  have h44 : LT A B A C := «proposition:19» A B C (by bk) h42
  have h45 : AO C A B A B C := «lemma:angleorderrespectscongruence» C A B A B D A B C (by bk) (by bk)
  have h49 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h46
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  have h51 : AO B A C A B C := «lemma:angleorderrespectscongruence2» C A B A B C B A C h45 (by bk)
  have h54 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h52
      exact nc_co_false h8 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h55 : TR C B A := h54
  have h57 : AO B A C C B A := «lemma:angleorderrespectscongruence» B A C A B C C B A h51 (by bk)
  have h58 : LT C B C A := «proposition:19» C B A h55 h57
  have h59 : EE C B B C := «cn:equalityreverse» C B
  have h60 : LT B C C A := «lemma:lessthancongruence2» C B C A B C h58 h59
  have h61 : EE C A A C := «cn:equalityreverse» C A
  have h62 : LT B C A C := «lemma:lessthancongruence» B C C A A C h60 h61
  exact (show (LT A B A C) ∧ (LT B C A C) by bk)

end Euclid
