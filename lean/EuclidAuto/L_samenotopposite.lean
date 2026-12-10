import EuclidAuto.Basic
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samenotopposite» (A B C D : 𝕄) (h1 : SS A B C D) :
    ¬(OS A C D B) := by
  have h7 : ¬(OS A C D B) := by
    intro h3
    have h4 : OS B C D B := «lemma:planeseparation» B A C D B (by bk) h3
    obtain ⟨M, h5'⟩ := id h4
    have h5 : BE B M B := h5'.1
    have h6 : ¬(BE B M B) := «axiom:betweennessidentity» B M
    exact h6 h5
  exact h7

end Euclid
