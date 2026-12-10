import EuclidAuto.Basic
import EuclidAuto.L_interior5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:4.19» (A D B C : 𝕄) (h1 : BE A D B) (h2 : EE A C A D) (h3 : EE B D B C) :
    C = D := by
  have h8 : EE D C D D := «lemma:interior5» A D B A D B C D h1 h1 (by bk) (by bk) (by bk) (by bk)
  have h12 : D = C := by
    have hf : (NE D C) → False := by
      intro h9
      have h10 : NE D D := «axiom:nocollapse» D C D D h9 h8
      exact h10 (show D = D by bk)
    exact Classical.byContradiction hf
  exact (show C = D by bk)

end Euclid
