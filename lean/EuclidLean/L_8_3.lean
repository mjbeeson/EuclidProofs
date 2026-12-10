import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_interior5
import EuclidLean.L_ray1

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.3» (A B C D : 𝕄) (h1 : RR A B C) (h2 : RA B C D) :
    RR A B D := by
  obtain ⟨E, h3⟩ := id h1
  have h4 : BE A B E := h3.1
  have h5 : EE A B E B := h3.2.1
  have h6 : EE A C E C := h3.2.2.1
  have h7 : EE B C B C := «cn:congruencereflexive» B C
  have h8 : EE C D C D := «cn:congruencereflexive» C D
  have h9 : EE B A B E := («lemma:congruenceflip» A B E B h5).1
  have h10 : EE C A C E := («lemma:congruenceflip» A C E C h6).1
  have h11 : (BE B D C) ∨ (C = D) ∨ (BE B C D) := «lemma:ray1» B C D h2
  have h33 : RR A B D := by
    rcases h11 with h13 | h24 | h27
    · have h14 : EE B D B D := «cn:congruencereflexive» B D
      have h15 : EE D C D C := «cn:congruencereflexive» D C
      have h16 : EE B A B E := h9
      have h17 : EE C A C E := h10
      have h18 : EE D A D E := «lemma:interior5» B D C B D C A E h13 h13 h14 h15 h16 h17
      have h19 : EE A D E D := («lemma:congruenceflip» D A D E h18).1
      have h20 : NE B D := («lemma:betweennotequal» B D C h13).2.1
      have h21 : (BE A B E) ∧ (EE A B E B) ∧ (EE A D E D) ∧ (NE B D) := ⟨h4, h5, h19, h20⟩
      have h22 : RR A B D := ⟨E, h4, h5, h19, h20⟩
      exact h22
    · have h25 : RR A B D := by subst h24; exact h1
      exact h25
    · have h28 : EE A D E D := «axiom:5-line» C D C D B A B E h8 h9 h10 h27 h27 h7
      have h29 : NE B D := («lemma:betweennotequal» B C D h27).2.2
      have h30 : (BE A B E) ∧ (EE A B E B) ∧ (EE A D E D) ∧ (NE B D) := ⟨h4, h5, h28, h29⟩
      have h31 : RR A B D := ⟨E, h4, h5, h28, h29⟩
      exact h31
  exact h33

end Euclid
