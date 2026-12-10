import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_insidenoton
import EuclidAuto.L_nothreeoncircle
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.02converse» (J E R S A B C : 𝕄) (h1 : CI J E R S) (h2 : NE R S) (h3 : ON A J) (h4 : ON B J) (h5 : NE A B) (h6 : CO A B C) (h7 : IC C J) :
    BE A C B := by
  have h8 : ¬(ON C J) := «lemma:insidenoton» J E R S C h1 h7 h2
  have h11 : NE C A := by
    intro h9
    have h10 : ON C J := by subst h9; exact h3
    exact h8 h10
  obtain ⟨P, Q, h13⟩ := «postulate:line-circle» J E R S C A h1 h7 (by bk)
  have h19 : CO A C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C Q by bk)))))
  have h22 : CO A B Q := «lemma:collinear4» C A B Q (by bk) (by bk) h11
  have h25 : B = Q := «lemma:nothreeoncircle» J E R S A B Q h1 h2 h3 h4 (by bk) (by bk) h5 (by bk)
  have h27 : BE P C B := by have hr := (show BE P C Q by bk); subst h25; exact hr
  have h35 : CO A B P := «lemma:collinear4» C A B P (by bk) (by bk) h11
  have h37 : A = P := «lemma:nothreeoncircle» J E R S B A P h1 h2 h4 h3 (by bk) (by bk) (by bk) (by bk)
  have h39 : BE A C B := by have hr := (show BE A C Q by bk); subst h25; exact hr
  exact h39

end Euclid
