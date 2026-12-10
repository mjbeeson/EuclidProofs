import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_planeseparation
import EuclidAuto.Prop29
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29C» (G B H D E : 𝕄) (h1 : PR G B H D) (h2 : SS B D G H) (h3 : BE E G H) :
    (EA E G B G H D) ∧ (RT B G H G H D) := by
  have h4 : NC G B H := («lemma:parallelNC» G B H D h1).1
  have h7 : NE G B := by
    intro h5
    have h6 : CO G B H := Or.inl h5
    exact nc_co_false h4 h6
  obtain ⟨A, h9⟩ := «lemma:extension» B G B G (by bk) (by bk)
  have h13 : CO A B G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A G B by bk))))))
  have h16 : PR H D A B := «lemma:collinearparallel» H D G B A (by bk) (by bk) (by bk)
  have h20 : PR H D G A := «lemma:collinearparallel» H D B A G (by bk) (by bk) (by bk)
  obtain ⟨a, g, h, d, m, h23⟩ := (show PR A G H D by bk)
  obtain ⟨C, h33⟩ := «lemma:extension» D H D H (by bk) (by bk)
  have h41 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G B by bk)))))
  have h45 : CO A B a := «lemma:collinear4» G A B a (by bk) (by bk) (by bk)
  have h47 : CO A B g := «lemma:collinear4» G A B g (by bk) (by bk) (by bk)
  have h48 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H C by bk)))))
  have h51 : CO D C h := «lemma:collinear4» H D C h (by bk) (by bk) (by bk)
  have h54 : CO D d C := «lemma:collinear4» H D d C (by bk) (by bk) (by bk)
  have h73 : ¬(ME A B C D) := by
    intro h60
    obtain ⟨M, h61⟩ := id h60
    have h66 : CO A G M := «lemma:collinear4» B A G M (by bk) (by bk) (by bk)
    have h68 : CO D H M := «lemma:collinear4» C D H M (by bk) (by bk) (by bk)
    have h71 : ME A G H D := ⟨M, (show NE A G by bk), (show NE H D by bk), h66, (show CO H D M by bk)⟩
    exact (show ¬(ME A G H D) by bk) h71
  have h74 : PR A B C D := ⟨a, g, h, d, m, (show NE A B by bk), (show NE C D by bk), (show CO A B a by bk), (show CO A B g by bk), (show NE a g by bk), (show CO C D h by bk), (show CO C D d by bk), (show NE h d by bk), h73, (show BE a m d by bk), (show BE h m g by bk)⟩
  have h79 : CO G H G := Or.inr (Or.inl (show G = G by bk))
  have h80 : NC G B H := («lemma:parallelNC» G B H D h1).1
  have h83 : OS B G H A := ⟨G, (show BE B G A by bk), h79, (show NC G H B by bk)⟩
  have h84 : OS D G H A := «lemma:planeseparation» D B G H A (by bk) h83
  have h85 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h84
  have h86 : (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := «proposition:29» A B C D G H E h74 (by bk) (by bk) (by bk) h85
  exact (show (EA E G B G H D) ∧ (RT B G H G H D) by bk)

end Euclid
