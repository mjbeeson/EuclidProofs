import EuclidLean.Basic
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidereflexive» (A B P : 𝕄) (h1 : NC A B P) :
    SS P P A B := by
  have h2 : A = A := «cn:equalityreflexive» A
  have h6 : NE P A := by
    intro h3
    have h4 : CO A B A := Or.inr (Or.inl h2)
    have h5 : CO A B P := by subst h3; exact h4
    exact nc_co_false h1 h5
  have h7 : NE A P := «lemma:inequalitysymmetric» P A h6
  obtain ⟨C, h8⟩ := «lemma:extension» P A A P h6 h7
  have h9 : BE P A C := h8.1
  have h10 : CO A B A := Or.inr (Or.inl h2)
  have h11 : SS P P A B := ⟨C, A, A, h10, h10, h9, h9, h1, h1⟩
  exact h11

end Euclid
