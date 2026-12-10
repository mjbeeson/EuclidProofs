import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:tarskiparallelflip» (A B C D : 𝕄) (h1 : TP A B C D) :
    (TP B A C D) ∧ (TP A B D C) ∧ (TP B A D C) := by
  have h2 : (NE A B) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (SS C D A B) := h1
  have h19 : ¬(ME A B D C) := by
    intro h9
    obtain ⟨T, h10⟩ := id h9
    have h18 : ME A B C D := ⟨T, (show NE A B by bk), (show NE C D by bk), (show CO A B T by bk), (show CO C D T by bk)⟩
    exact (show ¬(ME A B C D) by bk) h18
  have h21 : TP A B D C := ⟨(show NE A B by bk), (show NE D C by bk), h19, (show SS D C A B by bk)⟩
  have h29 : ¬(ME B A C D) := by
    intro h22
    obtain ⟨T, h23⟩ := id h22
    have h28 : ME A B C D := ⟨T, (show NE A B by bk), (show NE C D by bk), (show CO A B T by bk), (show CO C D T by bk)⟩
    exact (show ¬(ME A B C D) by bk) h28
  have h34 : TP B A C D := ⟨(show NE B A by bk), (show NE C D by bk), h29, (show SS C D B A by bk)⟩
  have h43 : ¬(ME B A D C) := by
    intro h35
    obtain ⟨T, h36⟩ := id h35
    have h42 : ME A B C D := ⟨T, (show NE A B by bk), (show NE C D by bk), (show CO A B T by bk), (show CO C D T by bk)⟩
    exact (show ¬(ME A B C D) by bk) h42
  have h45 : TP B A D C := ⟨(show NE B A by bk), (show NE D C by bk), h43, (show SS D C B A by bk)⟩
  exact (show (TP B A C D) ∧ (TP A B D C) ∧ (TP B A D C) by bk)

end Euclid
