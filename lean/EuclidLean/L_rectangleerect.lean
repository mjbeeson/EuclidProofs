import EuclidLean.Basic
import EuclidLean.L_PGrectangle
import EuclidLean.L_congruenceflip
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_twoperpsparallel
import EuclidLean.Prop33B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleerect» (D A B C : 𝕄) (h1 : RR D A B) (h2 : RR A B C) (h3 : EE A D B C) (h4 : SS D C A B) :
    RE A B C D := by
  have h5 : PR D A B C := «lemma:twoperpsparallel» D A B C h1 h2 h4
  have h6 : PR D A C B := («lemma:parallelflip» D A B C h5).2.1
  have h7 : EE D A C B := («lemma:congruenceflip» A D B C h3).1
  have h8 : (PR D C A B) ∧ (EE D C A B) := «proposition:33B» D A C B h6 h7 h4
  have h9 : PR D C A B := h8.1
  have h10 : PR A B D C := «lemma:parallelsymmetric» D C A B h9
  have h11 : PR A B C D := («lemma:parallelflip» A B D C h10).2.1
  have h12 : PR A D B C := («lemma:parallelflip» D A B C h5).1
  have h13 : PG A B C D := ⟨h11, h12⟩
  have h14 : RE A B C D := «lemma:PGrectangle» A B C D h13 h1
  exact h14

end Euclid
