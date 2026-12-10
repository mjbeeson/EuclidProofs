import EuclidLean.Basic
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGflip» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG B A D C := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h3 : PR A B C D := h2.1
  have h4 : PR A D B C := h2.2
  have h5 : PR B A D C := («lemma:parallelflip» A B C D h3).2.2
  have h6 : PR B C A D := «lemma:parallelsymmetric» A D B C h4
  have h7 : (PR B A D C) ∧ (PR B C A D) := ⟨h5, h6⟩
  have h8 : PG B A D C := ⟨h5, h6⟩
  exact h8

end Euclid
