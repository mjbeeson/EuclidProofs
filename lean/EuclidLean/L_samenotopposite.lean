import EuclidLean.Basic
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samenotopposite» (A B C D : 𝕄) (h1 : SS A B C D) :
    ¬(OS A C D B) := by
  have h2 : SS B A C D := («lemma:samesidesymmetric» A B C D h1).1
  have h7 : ¬(OS A C D B) := by
    intro h3
    have h4 : OS B C D B := «lemma:planeseparation» B A C D B h2 h3
    obtain ⟨M, h5'⟩ := id h4
    have h5 : BE B M B := h5'.1
    have h6 : ¬(BE B M B) := «axiom:betweennessidentity» B M
    exact h6 h5
  exact h7

end Euclid
