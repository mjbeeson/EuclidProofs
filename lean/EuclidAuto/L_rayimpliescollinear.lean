import EuclidAuto.Basic
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_collinear4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rayimpliescollinear» (A B C : 𝕄) (h1 : RA A B C) :
    CO A B C := by
  obtain ⟨J, h2⟩ := id h1
  have h3 : BE J A B := h2.2
  have h4 : BE J A C := h2.1
  have h5 : NE J A := («lemma:betweennotequal» J A C h4).2.1
  have h6 : CO J A B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h7 : CO J A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h8 : CO A B C := «lemma:collinear4» J A B C h6 h7 h5
  exact h8

end Euclid
