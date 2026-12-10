import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_supplements
import EuclidAuto.L_supplementsymmetric
import EuclidAuto.Prop27
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28B» (A G B C H D : 𝕄) (h1 : BE A G B) (h2 : BE C H D) (h3 : RT B G H G H D) (h4 : SS B D G H) :
    PR A B C D := by
  obtain ⟨a, b, d, c, e, h6⟩ := id h3
  have h11 : NE G H := («lemma:angledistinct» G H D e b d (by bk)).1
  have h14 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) h11
  have h15 : SU A G H H B := ⟨h14, h1⟩
  have h16 : SU B G H H A := «lemma:supplementsymmetric» A G H H B h15
  have h17 : EA e b d H G A := «lemma:supplements» a b c B G H e d H A (by bk) (by bk) h16
  have h19 : EA G H D H G A := «lemma:equalanglestransitive» G H D e b d H G A (by bk) h17
  have h20 : NC H G A := «lemma:equalanglesNC» G H D H G A h19
  have h22 : EA G H D A G H := «lemma:equalanglestransitive» G H D H G A A G H h19 (by bk)
  have h25 : CO G H G := Or.inr (Or.inl (show G = G by bk))
  have h26 : NC A G H := «lemma:equalanglesNC» G H D A G H h22
  have h29 : NC G H A := by
    have hf : (CO G H A) → False := by
      intro h27
      exact nc_co_false h26 (show CO A G H by bk)
    exact nc_of_not_co hf
  have h30 : OS A G H B := ⟨G, h1, h25, h29⟩
  have h31 : OS B G H A := «lemma:oppositesidesymmetric» A G H B h30
  have h32 : OS D G H A := «lemma:planeseparation» D B G H A (by bk) h31
  have h33 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h32
  have h34 : PR A B C D := «proposition:27» A G B C H D h1 h2 (by bk) h33
  exact h34

end Euclid
