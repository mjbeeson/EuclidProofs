import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.PropIII_07B_NC
import EuclidAuto.PropIII_07Bhelper2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:degenerate» (J E D G H A F : 𝕄) (h1 : CI J E E D) (h2 : ON G J) (h3 : ON H J) (h4 : NE G H) (h5 : BE A E D) (h6 : ON A J) (h7 : ON D J) (h8 : BE E F D) (h9 : EE F G F H) :
    (NC A D G) ∧ (NC A D H) := by
  have h10 : NE E G := «lemma:centernotoncircle» J E E D G h1 h2
  have h11 : BE A E F := «axiom:innertransitivity» A E D F h5 h8
  have h12 : ¬((CO A D G) ∧ (CO A D H)) := «proposition:III.07Bhelper2» J E D G H A F h1 h10 h2 h3 h4 h5 h6 h11 h9
  have h15 : (NC A D G) ∨ (NC A D H) := by
    have hf : (¬((NC A D G) ∨ (NC A D H))) → False := by
      intro h13
      have h14 : (CO A D G) ∧ (CO A D H) := ⟨co_of_not_nc (fun h => h13 (Or.inl h)), co_of_not_nc (fun h => h13 (Or.inr (h)))⟩
      exact h12 h14
    exact Classical.byContradiction hf
  have h27 : (NC A D G) ∧ (NC A D H) := by
    rcases h15 with h19 | h23
    · have h20 : NC A D H := «proposition:III.07B-NC» J E D H G A F h1 h3 h2 (by bk) h5 h6 h7 h8 (by bk) h19
      exact (show (NC A D G) ∧ (NC A D H) by bk)
    · have h24 : NC A D G := «proposition:III.07B-NC» J E D G H A F h1 h2 h3 h4 h5 h6 h7 h8 h9 h23
      exact (show (NC A D G) ∧ (NC A D H) by bk)
  exact h27

end Euclid
