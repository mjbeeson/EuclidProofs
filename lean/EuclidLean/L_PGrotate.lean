import EuclidLean.Basic
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGrotate» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG B C D A := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h3 : PR A B C D := h2.1
  have h4 : PR A D B C := h2.2
  have h5 : PR B C A D := «lemma:parallelsymmetric» A D B C h4
  have h6 : PR B C D A := («lemma:parallelflip» B C A D h5).2.1
  have h7 : PR B A C D := («lemma:parallelflip» A B C D h3).1
  have h8 : (PR B C D A) ∧ (PR B A C D) := ⟨h6, h7⟩
  have h9 : PG B C D A := ⟨h6, h7⟩
  exact h9

end Euclid
