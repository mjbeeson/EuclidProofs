import EuclidAuto.Basic
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.Prop28B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28C» (B G H D : 𝕄) (h1 : RT B G H G H D) (h2 : SS B D G H) :
    PR G B H D := by
  obtain ⟨v1_X, v2_U, v3_V, h3'⟩ := id h2
  have h3 : NC G H B := h3'.2.2.2.2.1
  obtain ⟨v4_X, v5_U, v6_V, h4'⟩ := id h2
  have h4 : NC G H D := h4'.2.2.2.2.2
  obtain ⟨A, h9⟩ := «lemma:extension» B G G B (by bk) (by bk)
  obtain ⟨C, h12⟩ := «lemma:extension» D H H D (by bk) (by bk)
  have h15 : PR A B C D := «proposition:28B» A G B C H D (by bk) (by bk) h1 h2
  have h16 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H C by bk)))))
  have h19 : PR A B H D := «lemma:collinearparallel» A B C D H h15 (by bk) (by bk)
  have h21 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B G A by bk)))))
  have h23 : PR H D G B := «lemma:collinearparallel» H D A B G (by bk) (by bk) (by bk)
  exact (show PR G B H D by bk)

end Euclid
