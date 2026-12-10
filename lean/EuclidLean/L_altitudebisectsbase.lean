import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:altitudebisectsbase» (A M B P : 𝕄) (h1 : BE A M B) (h2 : EE A P B P) (h3 : RR A M P) :
    MI A M B := by
  obtain ⟨C, h4⟩ := id h3
  have h5 : BE A M C := h4.1
  have h6 : EE A M C M := h4.2.1
  have h7 : EE A P C P := h4.2.2.1
  have h8 : NE M P := h4.2.2.2
  have h9 : BE C M A := «axiom:betweennesssymmetry» A M C h5
  have h10 : EE C M A M := «lemma:congruencesymmetric» A M C M h6
  have h11 : EE C P A P := «lemma:congruencesymmetric» A P C P h7
  have h12 : RR C M P := ⟨A, h9, h10, h11, h8⟩
  have h13 : RR P M A := «lemma:8.2» A M P h3
  obtain ⟨Q, h14⟩ := id h13
  have h15 : EE P M Q M := h14.2.1
  have h16 : EE P A Q A := h14.2.2.1
  have h17 : EE Q M P M := «lemma:congruencesymmetric» P M Q M h15
  have h18 : EE Q M P M := h17
  have h19 : RR P M C := «lemma:8.2» C M P h12
  have h20 : RA M C B := ⟨A, h1, h5⟩
  have h21 : RR P M B := «lemma:8.3» P M C B h19 h20
  obtain ⟨E, h22⟩ := id h21
  have h23 : EE P M E M := h22.2.1
  have h24 : EE P B E B := h22.2.2.1
  have h25 : EE P A P B := («lemma:congruenceflip» A P B P h2).1
  have h26 : BE P M E := h22.1
  have h27 : BE P M Q := h14.1
  have h28 : EE M Q P M := («lemma:congruenceflip» Q M P M h18).2.1
  have h29 : EE P M M Q := «lemma:congruencesymmetric» M Q P M h28
  have h30 : EE E M P M := «lemma:congruencesymmetric» P M E M h23
  have h31 : EE E M M Q := «lemma:congruencetransitive» E M P M M Q h30 h29
  have h32 : EE M E M Q := («lemma:congruenceflip» E M M Q h31).2.1
  have h33 : EE M Q M E := «lemma:congruencesymmetric» M E M Q h32
  have h34 : NE P M := («lemma:betweennotequal» P M Q h27).2.1
  have h35 : Q = E := «lemma:extensionunique» P M Q E h27 h26 h33
  have h36 : EE P B Q B := by subst h35; exact h24
  have h37 : EE A P P B := («lemma:congruenceflip» P A P B h25).2.1
  have h38 : EE A P Q B := «lemma:congruencetransitive» A P P B Q B h37 h36
  have h39 : EE A Q A P := («lemma:doublereverse» P A Q A h16).1
  have h40 : EE A Q Q B := «lemma:congruencetransitive» A Q A P Q B h39 h38
  have h41 : EE A Q B Q := («lemma:congruenceflip» A Q Q B h40).2.2
  have h42 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h43 : A = A := «cn:equalityreflexive» A
  have h44 : B = B := «cn:equalityreflexive» B
  have h45 : NC A M P := «lemma:rightangleNC» A M P h3
  have h48 : NC A P M := by
    have hf : (CO A P M) → False := by
      intro h46
      have h47 : CO A M P := («lemma:collinearorder» A P M h46).2.2.2.1
      exact nc_co_false h45 h47
    exact nc_of_not_co hf
  have h51 : NE A P := by
    intro h49
    have h50 : CO A P M := Or.inl h49
    exact nc_co_false h48 h50
  have h52 : NE P A := «lemma:inequalitysymmetric» A P h51
  have h53 : RA P A A := «lemma:ray4» P A A (Or.inr (Or.inl h43)) h52
  have h61 : NE P B := by
    intro h54
    have h55 : EE A P B P := h2
    have h56 : EE A P B B := by subst h54; exact h2
    have h60 : A = P := by
      have hf : (NE A P) → False := by
        intro h57
        have h58 : NE B B := «axiom:nocollapse» A P B B h57 h56
        have h59 : B = B := «cn:equalityreflexive» B
        exact h58 h59
      exact Classical.byContradiction hf
    exact h51 h60
  have h62 : RA P B B := «lemma:ray4» P B B (Or.inr (Or.inl h44)) h61
  have h63 : BE P M Q := h14.1
  have h64 : RA P M Q := «lemma:ray4» P Q M (Or.inr (Or.inr (h63))) h34
  have h65 : (RA P A A) ∧ (RA P B B) ∧ (RA P M Q) ∧ (RA P M Q) ∧ (EE P A P B) ∧ (EE P Q P Q) ∧ (EE A Q B Q) ∧ (NC A P M) := ⟨h53, h62, h64, h64, h25, h42, h41, h48⟩
  have h66 : EA A P M B P M := ⟨A, Q, B, Q, h53, h64, h62, h64, h25, h42, h41, h48⟩
  have h67 : EE P M P M := «cn:congruencereflexive» P M
  have h68 : (EE A M B M) ∧ (EA P A M P B M) ∧ (EA P M A P M B) := «proposition:04» P A P B M M h25 h67 h66
  have h69 : EE A M B M := h68.1
  have h70 : EE A M M B := («lemma:congruenceflip» A M B M h69).2.2
  have h71 : (BE A M B) ∧ (EE A M M B) := ⟨h1, h70⟩
  have h72 : MI A M B := ⟨h1, h70⟩
  exact h72

end Euclid
