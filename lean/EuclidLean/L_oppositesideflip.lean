import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:oppositesideflip» (P A B Q : 𝕄) (h1 : OS P A B Q) :
    OS P B A Q := by
  obtain ⟨r, h2⟩ := id h1
  have h3 : BE P r Q := h2.1
  have h4 : CO A B r := h2.2.1
  have h5 : NC A B P := h2.2.2
  have h6 : NC B A P := («lemma:NCorder» A B P h5).1
  have h7 : CO B A r := («lemma:collinearorder» A B r h4).1
  have h8 : OS P B A Q := ⟨r, h3, h7, h6⟩
  exact h8

end Euclid
