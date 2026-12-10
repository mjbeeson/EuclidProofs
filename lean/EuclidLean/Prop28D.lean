import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop28A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28D» (E G H B D : 𝕄) (h1 : BE E G H) (h2 : EA E G B G H D) (h3 : SS B D G H) :
    PR G B H D := by
  obtain ⟨v1_X, v2_U, v3_V, h4'⟩ := id h3
  have h4 : NC G H B := h4'.2.2.2.2.1
  obtain ⟨v4_X, v5_U, v6_V, h5'⟩ := id h3
  have h5 : NC G H D := h5'.2.2.2.2.2
  have h6 : NE H D := («lemma:NCdistinct» G H D h5).2.1
  have h7 : NE D H := «lemma:inequalitysymmetric» H D h6
  have h8 : NE G B := («lemma:NCdistinct» G H B h4).2.2.1
  have h9 : NE B G := «lemma:inequalitysymmetric» G B h8
  obtain ⟨A, h10⟩ := «lemma:extension» B G G B h9 h8
  have h11 : BE B G A := h10.1
  have h12 : BE A G B := «axiom:betweennesssymmetry» B G A h11
  obtain ⟨C, h13⟩ := «lemma:extension» D H H D h7 h6
  have h14 : BE D H C := h13.1
  have h15 : BE C H D := «axiom:betweennesssymmetry» D H C h14
  have h16 : PR A B C D := «proposition:28A» A G B C H D E h12 h15 h1 h2 h3
  have h17 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h18 : CO C D H := («lemma:collinearorder» D H C h17).2.2.1
  have h19 : NE H D := («lemma:NCdistinct» G H D h5).2.1
  have h20 : PR A B H D := «lemma:collinearparallel» A B C D H h16 h18 h19
  have h21 : PR H D A B := «lemma:parallelsymmetric» A B H D h20
  have h22 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h23 : CO A B G := («lemma:collinearorder» B G A h22).2.2.1
  have h24 : PR H D G B := «lemma:collinearparallel» H D A B G h21 h23 h8
  have h25 : PR G B H D := «lemma:parallelsymmetric» H D G B h24
  exact h25

end Euclid
