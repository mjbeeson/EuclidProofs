import EuclidAuto.Basic
import EuclidAuto.L_crisscross
import EuclidAuto.L_parallelNC
import EuclidAuto.L_samenotopposite
import EuclidAuto.Prop33
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:33B» (A B C D : 𝕄) (h1 : PR A B C D) (h2 : EE A B C D) (h3 : SS A C B D) :
    (PR A C B D) ∧ (EE A C B D) := by
  have h15 : ¬(CR A C B D) := by
    intro h4
    obtain ⟨M, h5⟩ := id h4
    have h8 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M D by bk)))))
    have h10 : NC A B D := («lemma:parallelNC» A B C D h1).2.2.2
    have h13 : OS A B D C := ⟨M, (show BE A M C by bk), (show CO B D M by bk), (show NC B D A by bk)⟩
    have h14 : ¬(OS A B D C) := «lemma:samenotopposite» A C B D h3
    exact h14 h13
  have h16 : CR A D C B := «lemma:crisscross» A B C D h1 h15
  obtain ⟨m, h17⟩ := id h16
  have h21 : (PR A C B D) ∧ (EE A C B D) := «proposition:33» A B C D m h1 h2 (by bk) (by bk)
  exact h21

end Euclid
