import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_congruenceflip
import EuclidLean.Prop04
import EuclidLean.Prop07

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equaltriangle» (A B C D : 𝕄) (h1 : TR A B C) (h2 : TR A D C) (h3 : SS B D A C) (h4 : EA B A C D A C) (h5 : EE A B A D) :
    B = D := by
  have h6 : EE A C A C := «cn:congruencereflexive» A C
  have h7 : (EE B C D C) ∧ (EA A B C A D C) ∧ (EA A C B A C D) := «proposition:04» A B A D C C h5 h6 h4
  have h8 : EE B C D C := h7.1
  have h9 : NC A B C := h1
  have h10 : NE A C := («lemma:NCdistinct» A B C h9).2.2.1
  have h11 : EE B A D A := («lemma:congruenceflip» A B A D h5).1
  have h12 : B = D := «proposition:07» A C B D h10 h11 h8 h3
  exact h12

end Euclid
