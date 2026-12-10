import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paralleldef2A» (A B C D : 𝕄) (h1 : TP A B C D) :
    PR A B C D := by
  have h2 : (NE A B) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (SS C D A B) := h1
  obtain ⟨e, a, b, h7⟩ := (show SS C D A B by bk)
  have h12 : CO C a e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C a e by bk)))))
  have h13 : CO D b e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D b e by bk)))))
  have h31 : NE a b := by
    intro h18
    have h20 : CO D a e := by subst h18; exact h13
    have h23 : CO e C D := «lemma:collinear4» a e C D (by bk) (by bk) (by bk)
    have h26 : CO D C b := «lemma:collinear4» e D C b (by bk) (by bk) (by bk)
    have h29 : ME A B C D := ⟨b, (show NE A B by bk), (show NE C D by bk), (show CO A B b by bk), (show CO C D b by bk)⟩
    exact (show ¬(ME A B C D) by bk) h29
  have h41 : NC C e D := by
    have hf : (CO C e D) → False := by
      intro h32
      have h34 : CO e D a := «lemma:collinear4» C e D a h32 (by bk) (by bk)
      have h36 : CO D C a := «lemma:collinear4» e D C a (by bk) h34 (by bk)
      have h39 : ME A B C D := ⟨a, (show NE A B by bk), (show NE C D by bk), (show CO A B a by bk), (show CO C D a by bk)⟩
      exact (show ¬(ME A B C D) by bk) h39
    exact nc_of_not_co hf
  obtain ⟨M, h44⟩ := «postulate:Pasch-inner» C a e D b (by bk) (by bk) h41
  have h49 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h51 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h53 : PR A B C D := ⟨a, b, C, D, M, (show NE A B by bk), (show NE C D by bk), (show CO A B a by bk), (show CO A B b by bk), h31, h49, h51, (show NE C D by bk), (show ¬(ME A B C D) by bk), (show BE a M D by bk), (show BE C M b by bk)⟩
  exact h53

end Euclid
