import EuclidAuto.Basic
import EuclidAuto.L_extension
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidereflexive» (A B P : 𝕄) (h1 : NC A B P) :
    SS P P A B := by
  have h6 : NE P A := by
    intro h3
    have h4 : CO A B A := Or.inr (Or.inl (show A = A by bk))
    have h5 : CO A B P := by subst h3; exact h4
    exact nc_co_false h1 h5
  obtain ⟨C, h8⟩ := «lemma:extension» P A A P h6 (by bk)
  have h10 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h11 : SS P P A B := ⟨C, A, A, h10, h10, (show BE P A C by bk), (show BE P A C by bk), h1, h1⟩
  exact h11

end Euclid
