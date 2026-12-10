import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angledistinct
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements
import EuclidLean.L_supplementsymmetric
import EuclidLean.Prop27

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28B» (A G B C H D : 𝕄) (h1 : BE A G B) (h2 : BE C H D) (h3 : RT B G H G H D) (h4 : SS B D G H) :
    PR A B C D := by
  have h5 : SS D B G H := («lemma:samesidesymmetric» B D G H h4).1
  obtain ⟨a, b, d, c, e, h6⟩ := id h3
  have h7 : SU a b c e d := h6.1
  have h8 : EA B G H a b c := h6.2.1
  have h9 : EA G H D e b d := h6.2.2
  have h10 : EA a b c B G H := «lemma:equalanglessymmetric» B G H a b c h8
  have h11 : NE G H := («lemma:angledistinct» G H D e b d h9).1
  have h12 : EA e b d G H D := «lemma:equalanglessymmetric» G H D e b d h9
  have h13 : H = H := «cn:equalityreflexive» H
  have h14 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h13)) h11
  have h15 : SU A G H H B := ⟨h14, h1⟩
  have h16 : SU B G H H A := «lemma:supplementsymmetric» A G H H B h15
  have h17 : EA e b d H G A := «lemma:supplements» a b c B G H e d H A h10 h7 h16
  have h18 : EA G H D e b d := «lemma:equalanglessymmetric» e b d G H D h12
  have h19 : EA G H D H G A := «lemma:equalanglestransitive» G H D e b d H G A h18 h17
  have h20 : NC H G A := «lemma:equalanglesNC» G H D H G A h19
  have h21 : EA H G A A G H := «lemma:ABCequalsCBA» H G A h20
  have h22 : EA G H D A G H := «lemma:equalanglestransitive» G H D H G A A G H h19 h21
  have h23 : EA A G H G H D := «lemma:equalanglessymmetric» G H D A G H h22
  have h24 : G = G := «cn:equalityreflexive» G
  have h25 : CO G H G := Or.inr (Or.inl h24)
  have h26 : NC A G H := «lemma:equalanglesNC» G H D A G H h22
  have h29 : NC G H A := by
    have hf : (CO G H A) → False := by
      intro h27
      have h28 : CO A G H := («lemma:collinearorder» G H A h27).2.2.1
      exact nc_co_false h26 h28
    exact nc_of_not_co hf
  have h30 : OS A G H B := ⟨G, h1, h25, h29⟩
  have h31 : OS B G H A := «lemma:oppositesidesymmetric» A G H B h30
  have h32 : OS D G H A := «lemma:planeseparation» D B G H A h5 h31
  have h33 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h32
  have h34 : PR A B C D := «proposition:27» A G B C H D h1 h2 h23 h33
  exact h34

end Euclid
