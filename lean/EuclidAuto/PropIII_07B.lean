import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.PropIII_07B_NC
import EuclidAuto.PropIII_07Bhelper2
import EuclidAuto.PropIII_07Bhelper3
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07B» (J E D A F G K H : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : NE E G) (h5 : NE F E) (h6 : ON G J) (h7 : ON K J) (h8 : ON H J) (h9 : ON A J) (h10 : ON D J) (h11 : NE G H) (h12 : EE F G F H) (h13 : EE F G F K) :
    (K = G) ∨ (K = H) := by
  have h16 : EE F K F H := «lemma:congruencetransitive» F K F G F H (by bk) h12
  have h18 : BE A E F := «axiom:innertransitivity» A E D F h2 h3
  have h19 : NE E H := «lemma:centernotoncircle» J E E D H h1 h8
  have h43 : (K = G) ∨ (K = H) := by
    have hf : (¬((K = G) ∨ (K = H))) → False := by
      intro h20
      have h21 : (NE K G) ∧ (NE K H) := ⟨fun h => h20 (Or.inl h), fun h => h20 (Or.inr (h))⟩
      have h25 : IC E J := ⟨E, E, D, h1, Or.inl (show E = E by bk)⟩
      have h26 : ¬((CO A D G) ∧ (CO A D H)) := «proposition:III.07Bhelper2» J E D G H A F h1 h4 h6 h8 h11 h2 h9 h18 h12
      have h29 : (NC A D G) ∨ (NC A D H) := by
        have hf : (¬((NC A D G) ∨ (NC A D H))) → False := by
          intro h27
          have h28 : (CO A D G) ∧ (CO A D H) := ⟨co_of_not_nc (fun h => h27 (Or.inl h)), co_of_not_nc (fun h => h27 (Or.inr (h)))⟩
          exact h26 h28
        exact Classical.byContradiction hf
      have h42 : (K = G) ∨ (K = H) := by
        rcases h29 with h31 | h37
        · have h33 : NC A D H := «proposition:III.07B-NC» J E D H G A F h1 h8 h6 (by bk) h2 h9 h10 h3 (by bk) h31
          have h34 : K = G := «proposition:III.07Bhelper3» J E D G H K A F h1 h4 h6 h8 h7 h11 h2 h9 h10 h3 h12 h16 h31 h33 (by bk)
          exact (show (K = G) ∨ (K = H) by bk)
        · have h38 : NC A D G := «proposition:III.07B-NC» J E D G H A F h1 h6 h8 h11 h2 h9 h10 h3 h12 h37
          have h39 : K = H := «proposition:III.07Bhelper3» J E D H G K A F h1 h19 h8 h6 h7 (by bk) h2 h9 h10 h3 (by bk) (by bk) h37 h38 (by bk)
          exact (show (K = G) ∨ (K = H) by bk)
      exact h20 h42
    exact Classical.byContradiction hf
  exact h43

end Euclid
