import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_interior5
import EuclidLean.L_linereflectionisometry
import EuclidLean.L_rightreverse
import EuclidLean.Prop10

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:10.12» (A B C H : 𝕄) (h1 : RR A B C) (h2 : RR A B H) (h3 : EE B C B H) :
    EE A C A H := by
  obtain ⟨D, h4⟩ := id h1
  have h5 : BE A B D := h4.1
  have h6 : EE A B D B := h4.2.1
  obtain ⟨F, h7⟩ := id h2
  have h8 : BE A B F := h7.1
  have h9 : EE A B F B := h7.2.1
  have h10 : EE A H F H := h7.2.2.1
  have h11 : EE D B A B := «lemma:congruencesymmetric» A B D B h6
  have h12 : EE D B F B := «lemma:congruencetransitive» D B A B F B h11 h9
  have h13 : EE B F B D := («lemma:doublereverse» D B F B h12).1
  have h14 : F = D := «lemma:extensionunique» A B F D h8 h5 h13
  have h15 : EE A H D H := by subst h14; exact h10
  have h78 : EE A C A H := by
    have hor : (C = H) ∨ (NE C H) := Classical.byCases (fun h : C = H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h17 | h21
    · have h18 : EE A C A C := «cn:congruencereflexive» A C
      have h19 : EE A C A H := by subst h17; exact h18
      exact h19
    · obtain ⟨M, h22⟩ := «proposition:10» C H h21
      have h23 : BE C M H := h22.1
      have h24 : EE M C M H := h22.2
      have h25 : EE C B H B := («lemma:doublereverse» B C B H h3).2
      have h76 : EE A C A H := by
        have hor : (B = M) ∨ (NE B M) := Classical.byCases (fun h : B = M => Or.inl h) (fun h => Or.inr h)
        rcases hor with h27 | h37
        · have h28 : RR A B C := h1
          have h29 : RR C B A := «lemma:8.2» A B C h28
          have h30 : BE C B H := by subst h27; exact h23
          have h31 : EE M C M H := h22.2
          have h32 : EE B C B H := h3
          have h33 : EE C B B H := («lemma:congruenceflip» B C B H h32).2.1
          have h34 : EE C A H A := «lemma:rightreverse» C B A H h29 h30 h33
          have h35 : EE A C A H := («lemma:congruenceflip» C A H A h34).1
          exact h35
        · have h38 : NE M B := «lemma:inequalitysymmetric» B M h37
          have h39 : BE C M H := h22.1
          have h40 : EE C M H M := («lemma:congruenceflip» M C M H h24).1
          have h41 : EE C B H B := h25
          have h42 : RR C M B := ⟨H, h39, h40, h41, h38⟩
          have h43 : RR B M C := «lemma:8.2» C M B h42
          have h44 : EE A C D C := h4.2.2.1
          have h45 : EE A H D H := h15
          have h46 : BE C M H := h22.1
          have h47 : EE C A C D := («lemma:congruenceflip» A C D C h44).1
          have h48 : EE H A H D := («lemma:congruenceflip» A H D H h45).1
          have h49 : EE C M C M := «cn:congruencereflexive» C M
          have h50 : EE M H M H := «cn:congruencereflexive» M H
          have h51 : EE M A M D := «lemma:interior5» C M H C M H A D h46 h46 h49 h50 h47 h48
          have h52 : EE A M D M := («lemma:congruenceflip» M A M D h51).1
          have h53 : NE B M := «lemma:inequalitysymmetric» M B h38
          have h54 : BE A B D := h4.1
          have h55 : EE A B D B := h4.2.1
          have h56 : EE A M D M := h52
          have h57 : RR A B M := ⟨D, h54, h55, h56, h53⟩
          have h58 : BE C M H := h22.1
          have h59 : EE M C M H := h22.2
          have h60 : BE A B D := h4.1
          have h61 : EE B A B D := («lemma:congruenceflip» A B D B h55).1
          have h62 : RR M B A := «lemma:8.2» A B M h57
          have h63 : RR B M C := h43
          have h64 : EE C A H D := «lemma:linereflectionisometry» B M C A H D h63 h62 h58 h60 h59 h61
          have h65 : EE A C D H := («lemma:congruenceflip» C A H D h64).1
          have h66 : RR A B H := h2
          have h67 : BE A B D := h4.1
          have h68 : EE A B B D := («lemma:congruenceflip» B A B D h61).2.1
          have h69 : EE A H D H := «lemma:rightreverse» A B H D h66 h67 h68
          have h70 : EE D H A H := «lemma:congruencesymmetric» A H D H h69
          have h71 : EE C A H D := («lemma:congruenceflip» A C D H h65).1
          have h72 : EE H D H A := («lemma:congruenceflip» D H A H h70).1
          have h73 : EE C A H A := «lemma:congruencetransitive» C A H D H A h71 h72
          have h74 : EE A C A H := («lemma:congruenceflip» C A H A h73).1
          exact h74
      exact h76
  exact h78

end Euclid
