import EuclidAuto.Basic
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.Prop28A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28D» (E G H B D : 𝕄) (h1 : BE E G H) (h2 : EA E G B G H D) (h3 : SS B D G H) :
    PR G B H D := by
  obtain ⟨v1_X, v2_U, v3_V, h4'⟩ := id h3
  have h4 : NC G H B := h4'.2.2.2.2.1
  obtain ⟨v4_X, v5_U, v6_V, h5'⟩ := id h3
  have h5 : NC G H D := h5'.2.2.2.2.2
  obtain ⟨A, h10⟩ := «lemma:extension» B G G B (by bk) (by bk)
  obtain ⟨C, h13⟩ := «lemma:extension» D H H D (by bk) (by bk)
  have h16 : PR A B C D := «proposition:28A» A G B C H D E (by bk) (by bk) h1 h2 h3
  have h17 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H C by bk)))))
  have h20 : PR A B H D := «lemma:collinearparallel» A B C D H h16 (by bk) (by bk)
  have h22 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B G A by bk)))))
  have h24 : PR H D G B := «lemma:collinearparallel» H D A B G (by bk) (by bk) (by bk)
  exact (show PR G B H D by bk)

end Euclid
