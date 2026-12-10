import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_extension
import EuclidAuto.Prop29
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29B» (A G H D : 𝕄) (h1 : PR A G H D) (h2 : OS A G H D) :
    EA A G H G H D := by
  obtain ⟨a, g, h, d, m, h3⟩ := id h1
  have h21 : NE H G := by
    intro h13
    have h15 : CO H D H := Or.inr (Or.inl (show H = H by bk))
    have h17 : CO A G G := Or.inr (Or.inr (Or.inl (show G = G by bk)))
    have h18 : CO A G H := by subst h13; exact h17
    have h19 : ME A G H D := ⟨H, (show NE A G by bk), (show NE H D by bk), h18, h15⟩
    exact (show ¬(ME A G H D) by bk) h19
  obtain ⟨B, h22⟩ := «lemma:extension» A G A G (by bk) (by bk)
  obtain ⟨C, h23⟩ := «lemma:extension» D H D H (by bk) (by bk)
  obtain ⟨E, h24⟩ := «lemma:extension» H G H G h21 h21
  have h32 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G B by bk)))))
  have h36 : CO A B a := «lemma:collinear4» G A B a (by bk) (by bk) (by bk)
  have h38 : CO A B g := «lemma:collinear4» G A B g (by bk) (by bk) (by bk)
  have h39 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H C by bk)))))
  have h42 : CO D C h := «lemma:collinear4» H D C h (by bk) (by bk) (by bk)
  have h45 : CO D d C := «lemma:collinear4» H D d C (by bk) (by bk) (by bk)
  have h64 : ¬(ME A B C D) := by
    intro h51
    obtain ⟨M, h52⟩ := id h51
    have h57 : CO A G M := «lemma:collinear4» B A G M (by bk) (by bk) (by bk)
    have h59 : CO D H M := «lemma:collinear4» C D H M (by bk) (by bk) (by bk)
    have h62 : ME A G H D := ⟨M, (show NE A G by bk), (show NE H D by bk), h57, (show CO H D M by bk)⟩
    exact (show ¬(ME A G H D) by bk) h62
  have h65 : PR A B C D := ⟨a, g, h, d, m, (show NE A B by bk), (show NE C D by bk), (show CO A B a by bk), (show CO A B g by bk), (show NE a g by bk), (show CO C D h by bk), (show CO C D d by bk), (show NE h d by bk), h64, (show BE a m d by bk), (show BE h m g by bk)⟩
  have h69 : (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := «proposition:29» A B C D G H E h65 (by bk) (by bk) (by bk) h2
  exact (show EA A G H G H D by bk)

end Euclid
