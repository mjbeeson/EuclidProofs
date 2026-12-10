import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_NChelper
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squareparallelogram
import EuclidAuto.Prop04
import EuclidAuto.Prop06
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.9» (A B C D : 𝕄) (h1 : SQ A B C D) :
    ∃ J M, (CI J M M A) ∧ (ON A J) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h10 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h11⟩ := «lemma:diagonalsbisect» A B C D h10
  have h14 : (BE A M C) ∧ (EE A M M C) := (show MI A M C by bk)
  have h17 : (BE B M D) ∧ (EE B M M D) := (show MI B M D by bk)
  have h20 : NC A B C := «lemma:rightangleNC» A B C (by bk)
  have h21 : NC B C D := «lemma:rightangleNC» B C D (by bk)
  have h22 : NC C D A := «lemma:rightangleNC» C D A (by bk)
  have h23 : NC D A B := «lemma:rightangleNC» D A B (by bk)
  have h24 : EE B A A B := «cn:equalityreverse» B A
  have h26 : EE B C D A := «lemma:congruencetransitive» B C A B D A (by bk) (by bk)
  have h28 : RR B A D := «lemma:8.2» D A B (by bk)
  have h29 : EA A B C B A D := «lemma:Euclid4» A B C B A D (by bk) h28
  have h30 : EE A C B D := («proposition:04» B A A B C D h24 (by bk) h29).1
  have h31 : EA B A C A B D := («proposition:04» B A A B C D h24 (by bk) h29).2.1
  have h34 : EA C A B A B D := «lemma:equalanglestransitive» C A B B A C A B D (by bk) h31
  have h37 : EA C A B D B A := «lemma:equalanglestransitive» C A B A B D D B A h34 (by bk)
  have h41 : RA A C M := «lemma:ray4» A M C (Or.inl (show BE A M C by bk)) (by bk)
  have h45 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h47 : EA C A B M A B := «lemma:equalangleshelper» C A B C A B M B (by bk) h41 h45
  have h51 : RA B D M := «lemma:ray4» B M D (Or.inl (show BE B M D by bk)) (by bk)
  have h55 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h58 : EA D B A M B A := «lemma:equalangleshelper» D B A D B A M A (by bk) h51 h55
  have h60 : EA M A B D B A := «lemma:equalanglestransitive» M A B C A B D B A (by bk) h37
  have h61 : EA M A B M B A := «lemma:equalanglestransitive» M A B D B A M B A h60 h58
  have h63 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M C by bk)))))
  have h66 : NC A M B := «lemma:NChelper» A C B A M (by bk) h63 (by bk) (by bk)
  have h68 : TR M A B := (show NC M A B by bk)
  have h69 : EE M A M B := «proposition:06» M A B h68 h61
  have h76 : EE M B M C := «lemma:congruencetransitive» M B M A M C (by bk) (by bk)
  have h79 : EE M C M D := «lemma:congruencetransitive» M C M B M D (by bk) (by bk)
  have h82 : EE M D M A := «lemma:congruencetransitive» M D M C M A (by bk) (by bk)
  obtain ⟨J, h84⟩ := «postulate:Euclid3» M A (by bk)
  have h86 : ON A J := ⟨M, A, M, h84, (show EE M A M A by bk), (show NE M A by bk)⟩
  have h88 : ON B J := ⟨M, A, M, h84, (show EE M B M A by bk), (show NE M A by bk)⟩
  have h89 : ON C J := ⟨M, A, M, h84, (show EE M C M A by bk), (show NE M A by bk)⟩
  have h90 : ON D J := ⟨M, A, M, h84, h82, (show NE M A by bk)⟩
  exact ⟨J, M, (show (CI J M M A) ∧ (ON A J) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) by bk)⟩

end Euclid
