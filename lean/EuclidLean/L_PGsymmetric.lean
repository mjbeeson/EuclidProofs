import EuclidLean.Basic
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:PGsymmetric» (A B C D : 𝕄) (h1 : PG A B C D) :
    PG C D A B := by
  have h2 : (PR A B C D) ∧ (PR A D B C) := h1
  have h3 : PR A B C D := h2.1
  have h4 : PR A D B C := h2.2
  have h5 : PR C D A B := «lemma:parallelsymmetric» A B C D h3
  have h6 : PR B C A D := «lemma:parallelsymmetric» A D B C h4
  have h7 : PR C B D A := («lemma:parallelflip» B C A D h6).2.2
  have h8 : (PR C D A B) ∧ (PR C B D A) := ⟨h5, h7⟩
  have h9 : PG C D A B := ⟨h5, h7⟩
  exact h9

end Euclid
