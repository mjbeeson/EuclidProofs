import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.Prop04
import EuclidAuto.Prop16
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:26helper» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : EA A B C D E F) (h3 : EA B C A E F D) (h4 : EE A B D E) :
    ¬(LT E F B C) := by
  have h5 : NC A B C := h1
  have h7 : NE A B := («lemma:angledistinct» A B C A B C (by bk)).1
  have h9 : NE B C := («lemma:angledistinct» B C A E F D h3).1
  have h11 : NE A C := («lemma:angledistinct» A B C A B C (by bk)).2.2.1
  have h62 : ¬(LT E F B C) := by
    intro h13
    obtain ⟨H, h14⟩ := id h13
    have h19 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
    have h20 : RA B C H := «lemma:ray4» B H C (Or.inl (show BE B H C by bk)) h9
    have h21 : EA A B C A B H := «lemma:equalangleshelper» A B C A B C A H (by bk) h19 h20
    have h23 : EA A B H D E F := «lemma:equalanglestransitive» A B H A B C D E F (by bk) h2
    have h25 : (EE A H D F) ∧ (EA B A H E D F) ∧ (EA B H A E F D) := «proposition:04» B A E D H F (by bk) (by bk) h23
    have h34 : NC A C H := by
      have hf : (CO A C H) → False := by
        intro h27
        have h29 : CO B H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B H C by bk)))))
        have h32 : CO C A B := «lemma:collinear4» H C A B (by bk) (by bk) (by bk)
        exact nc_co_false h5 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h35 : TR A C H := h34
    have h37 : AO H C A A H B := («proposition:16» A C H B h35 (by bk)).2
    have h38 : RA C B H := «lemma:ray4» C H B (Or.inl (show BE C H B by bk)) (by bk)
    have h40 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
    have h43 : NC B C A := by
      have hf : (CO B C A) → False := by
        intro h41
        exact nc_co_false h5 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h45 : EA B C A H C A := «lemma:equalangleshelper» B C A B C A H A (by bk) h38 h40
    have h46 : AO B C A A H B := «lemma:angleorderrespectscongruence2» H C A A H B B C A h37 h45
    have h47 : AO E F D A H B := «lemma:angleorderrespectscongruence2» B C A A H B E F D h46 (by bk)
    have h57 : NC A H B := by
      have hf : (CO A H B) → False := by
        intro h49
        have h51 : CO B H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B H C by bk)))))
        have h55 : CO B A C := «lemma:collinear4» H B A C (by bk) (by bk) (by bk)
        exact nc_co_false h5 (show CO A B C by bk)
      exact nc_of_not_co hf
    have h59 : EA A H B E F D := «lemma:equalanglestransitive» A H B B H A E F D (by bk) (by bk)
    have h60 : AO A H B A H B := «lemma:angleorderrespectscongruence2» E F D A H B A H B h47 h59
    have h61 : ¬(AO A H B A H B) := «lemma:angletrichotomy» A H B A H B h60
    exact h61 h60
  exact h62

end Euclid
