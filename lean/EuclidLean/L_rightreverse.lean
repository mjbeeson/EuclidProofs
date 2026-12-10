import EuclidLean.Basic
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extensionunique

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightreverse» (A B C D : 𝕄) (h1 : RR A B C) (h2 : BE A B D) (h3 : EE A B B D) :
    EE A C D C := by
  obtain ⟨E, h4⟩ := id h1
  have h5 : BE A B E := h4.1
  have h6 : EE A B E B := h4.2.1
  have h7 : EE A C E C := h4.2.2.1
  have h8 : EE B D A B := «lemma:congruencesymmetric» A B B D h3
  have h9 : EE B D E B := «lemma:congruencetransitive» B D A B E B h8 h6
  have h10 : EE B D B E := («lemma:congruenceflip» B D E B h9).2.2
  have h11 : D = E := «lemma:extensionunique» A B D E h2 h5 h10
  have h12 : EE A C D C := by subst h11; exact h7
  exact h12

end Euclid
