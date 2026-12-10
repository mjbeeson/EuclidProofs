import EuclidLean.Basic
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.PropIII_07B_NC
import EuclidLean.PropIII_07Bhelper2
import EuclidLean.PropIII_07Bhelper3

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07B» (J E D A F G K H : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : NE E G) (h5 : NE F E) (h6 : ON G J) (h7 : ON K J) (h8 : ON H J) (h9 : ON A J) (h10 : ON D J) (h11 : NE G H) (h12 : EE F G F H) (h13 : EE F G F K) :
    (K = G) ∨ (K = H) := by
  have h14 : NE H G := «lemma:inequalitysymmetric» G H h11
  have h15 : EE F K F G := «lemma:congruencesymmetric» F G F K h13
  have h16 : EE F K F H := «lemma:congruencetransitive» F K F G F H h15 h12
  have h17 : EE F H F G := «lemma:congruencesymmetric» F G F H h12
  have h18 : BE A E F := «axiom:innertransitivity» A E D F h2 h3
  have h19 : NE E H := «lemma:centernotoncircle» J E E D H h1 h8
  have h43 : (K = G) ∨ (K = H) := by
    have hf : (¬((K = G) ∨ (K = H))) → False := by
      intro h20
      have h21 : (NE K G) ∧ (NE K H) := ⟨fun h => h20 (Or.inl h), fun h => h20 (Or.inr (h))⟩
      have h22 : NE K G := h21.1
      have h23 : NE K H := h21.2
      have h24 : E = E := «cn:equalityreflexive» E
      have h25 : IC E J := ⟨E, E, D, h1, Or.inl h24⟩
      have h26 : ¬((CO A D G) ∧ (CO A D H)) := «proposition:III.07Bhelper2» J E D G H A F h1 h4 h6 h8 h11 h2 h9 h18 h12
      have h29 : (NC A D G) ∨ (NC A D H) := by
        have hf : (¬((NC A D G) ∨ (NC A D H))) → False := by
          intro h27
          have h28 : (CO A D G) ∧ (CO A D H) := ⟨co_of_not_nc (fun h => h27 (Or.inl h)), co_of_not_nc (fun h => h27 (Or.inr (h)))⟩
          exact h26 h28
        exact Classical.byContradiction hf
      have h42 : (K = G) ∨ (K = H) := by
        rcases h29 with h31 | h37
        · have h32 : NE H G := «lemma:inequalitysymmetric» G H h11
          have h33 : NC A D H := «proposition:III.07B-NC» J E D H G A F h1 h8 h6 h32 h2 h9 h10 h3 h17 h31
          have h34 : K = G := «proposition:III.07Bhelper3» J E D G H K A F h1 h4 h6 h8 h7 h11 h2 h9 h10 h3 h12 h16 h31 h33 h23
          have h35 : (K = G) ∨ (K = H) := Or.inl h34
          exact h35
        · have h38 : NC A D G := «proposition:III.07B-NC» J E D G H A F h1 h6 h8 h11 h2 h9 h10 h3 h12 h37
          have h39 : K = H := «proposition:III.07Bhelper3» J E D H G K A F h1 h19 h8 h6 h7 h14 h2 h9 h10 h3 h17 h15 h37 h38 h22
          have h40 : (K = G) ∨ (K = H) := Or.inr (h39)
          exact h40
      exact h20 h42
    exact Classical.byContradiction hf
  exact h43

end Euclid
