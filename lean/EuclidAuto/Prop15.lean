import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_supplements
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:15» (A E B C D : 𝕄) (h1 : BE A E B) (h2 : BE C E D) (h3 : NC A E C) :
    (EA A E C D E B) ∧ (EA C E B A E D) := by
  have h17 : NC B E D := by
    have hf : (CO B E D) → False := by
      intro h8
      have h9 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h11 : CO E A D := «lemma:collinear4» B E A D (by bk) h8 (by bk)
      have h12 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h15 : CO E C A := «lemma:collinear4» D E C A (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A E C by bk)
    exact nc_of_not_co hf
  have h21 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h22 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h24 : SU B E D D A := ⟨h21, (show BE B E A by bk)⟩
  have h26 : SU D E B B C := ⟨h22, (show BE D E C by bk)⟩
  have h34 : NC A E D := by
    have hf : (CO A E D) → False := by
      intro h27
      have h28 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h32 : CO E C A := «lemma:collinear4» D E C A (by bk) (by bk) (by bk)
      exact nc_co_false h3 (show CO A E C by bk)
    exact nc_of_not_co hf
  have h36 : EA D E A B E C := «lemma:supplements» B E D D E B D A B C (by bk) h24 h26
  have h43 : NC B E C := by
    have hf : (CO B E C) → False := by
      intro h37
      have h38 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h41 : CO E A C := «lemma:collinear4» B E A C (by bk) h37 (by bk)
      exact nc_co_false h3 (show CO A E C by bk)
    exact nc_of_not_co hf
  have h45 : EA D E A C E B := «lemma:equalanglestransitive» D E A B E C C E B h36 (by bk)
  have h47 : EA A E D C E B := «lemma:equalanglestransitive» A E D D E A C E B (by bk) h45
  have h52 : NE E C := by
    intro h50
    have h51 : CO B E C := Or.inr (Or.inr (Or.inl h50))
    exact nc_co_false h43 h51
  have h53 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) h52
  have h54 : SU B E C C A := ⟨h53, (show BE B E A by bk)⟩
  have h56 : SU C E B B D := ⟨h22, (show BE C E D by bk)⟩
  have h64 : NC A E C := by
    have hf : (CO A E C) → False := by
      intro h57
      have h58 : CO D E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D E C by bk)))))
      have h62 : CO E D A := «lemma:collinear4» C E D A (by bk) (by bk) (by bk)
      exact nc_co_false h34 (show CO A E D by bk)
    exact nc_of_not_co hf
  have h66 : EA C E A B E D := «lemma:supplements» B E C C E B C A B D (by bk) h54 h56
  have h73 : NC B E D := by
    have hf : (CO B E D) → False := by
      intro h67
      have h68 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h71 : CO E A D := «lemma:collinear4» B E A D (by bk) h67 (by bk)
      exact nc_co_false h34 (show CO A E D by bk)
    exact nc_of_not_co hf
  have h75 : EA C E A D E B := «lemma:equalanglestransitive» C E A B E D D E B h66 (by bk)
  have h77 : EA A E C D E B := «lemma:equalanglestransitive» A E C C E A D E B (by bk) h75
  exact (show (EA A E C D E B) ∧ (EA C E B A E D) by bk)

end Euclid
