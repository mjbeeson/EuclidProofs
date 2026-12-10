import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.Prop03
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:06a» (A B C : 𝕄) (h1 : TR A B C) (h2 : EA A B C A C B) :
    ¬(LT A C A B) := by
  have h3 : NE A B := («lemma:angledistinct» A B C A C B h2).1
  have h4 : NE A C := («lemma:angledistinct» A B C A C B h2).2.2.1
  have h7 : NE B C := («lemma:angledistinct» A B C A C B h2).2.1
  have h58 : ¬(LT A C A B) := by
    intro h9
    have h10 : EE B A A B := «cn:equalityreverse» B A
    obtain ⟨D, h11⟩ := «proposition:03» A C A B B A h9 h10
    have h15 : RA B A D := «lemma:ray4» B D A (Or.inl (show BE B D A by bk)) (by bk)
    have h17 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h7
    have h18 : NC A B C := h1
    have h20 : EA A B C D B C := «lemma:equalangleshelper» A B C A B C D C (by bk) h15 h17
    have h22 : EA D B C A C B := «lemma:equalanglestransitive» D B C A B C A C B (by bk) h2
    have h24 : EE B C C B := «cn:equalityreverse» B C
    have h25 : (EE D C A B) ∧ (EA B D C C A B) ∧ (EA B C D C B A) := «proposition:04» B D C A C B (by bk) h24 h22
    have h29 : NC C B A := by
      have hf : (CO C B A) → False := by
        intro h27
        exact nc_co_false h18 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h31 : EA B C D A B C := «lemma:equalanglestransitive» B C D C B A A B C (by bk) (by bk)
    have h33 : EA B C D A C B := «lemma:equalanglestransitive» B C D A B C A C B h31 (by bk)
    have h36 : NC A C B := by
      have hf : (CO A C B) → False := by
        intro h34
        exact nc_co_false h18 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h38 : EA B C D B C A := «lemma:equalanglestransitive» B C D A C B B C A h33 (by bk)
    have h42 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
    have h43 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
    have h53 : NC B C D := by
      have hf : (CO B C D) → False := by
        intro h45
        have h46 : CO B D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B D A by bk)))))
        have h51 : CO B A C := «lemma:collinear4» D B A C (by bk) (by bk) (by bk)
        exact nc_co_false h18 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h55 : AO B C D B C A := ⟨B, D, A, (show BE B D A by bk), h42, h43, (show EA B C D B C D by bk)⟩
    have h56 : AO B C A B C A := «lemma:angleorderrespectscongruence2» B C D B C A B C A h55 (by bk)
    have h57 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h56
    exact h57 h56
  exact h58

end Euclid
