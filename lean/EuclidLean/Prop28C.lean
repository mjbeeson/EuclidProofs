import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop28B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28C» (B G H D : 𝕄) (h1 : RT B G H G H D) (h2 : SS B D G H) :
    PR G B H D := by
  obtain ⟨v1_X, v2_U, v3_V, h3'⟩ := id h2
  have h3 : NC G H B := h3'.2.2.2.2.1
  obtain ⟨v4_X, v5_U, v6_V, h4'⟩ := id h2
  have h4 : NC G H D := h4'.2.2.2.2.2
  have h5 : NE H D := («lemma:NCdistinct» G H D h4).2.1
  have h6 : NE D H := «lemma:inequalitysymmetric» H D h5
  have h7 : NE G B := («lemma:NCdistinct» G H B h3).2.2.1
  have h8 : NE B G := «lemma:inequalitysymmetric» G B h7
  obtain ⟨A, h9⟩ := «lemma:extension» B G G B h8 h7
  have h10 : BE B G A := h9.1
  have h11 : BE A G B := «axiom:betweennesssymmetry» B G A h10
  obtain ⟨C, h12⟩ := «lemma:extension» D H H D h6 h5
  have h13 : BE D H C := h12.1
  have h14 : BE C H D := «axiom:betweennesssymmetry» D H C h13
  have h15 : PR A B C D := «proposition:28B» A G B C H D h11 h14 h1 h2
  have h16 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h17 : CO C D H := («lemma:collinearorder» D H C h16).2.2.1
  have h18 : NE H D := («lemma:NCdistinct» G H D h4).2.1
  have h19 : PR A B H D := «lemma:collinearparallel» A B C D H h15 h17 h18
  have h20 : PR H D A B := «lemma:parallelsymmetric» A B H D h19
  have h21 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h22 : CO A B G := («lemma:collinearorder» B G A h21).2.2.1
  have h23 : PR H D G B := «lemma:collinearparallel» H D A B G h20 h22 h7
  have h24 : PR G B H D := «lemma:parallelsymmetric» H D G B h23
  exact h24

end Euclid
