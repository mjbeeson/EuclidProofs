import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearright» (A B D C : 𝕄) (h1 : RR A B D) (h2 : CO A B C) (h3 : NE C B) :
    RR C B D := by
  have h4 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h2
  have h5 : NC A B D := «lemma:rightangleNC» A B D h1
  have h11 : NE A B := by
    intro h6
    have h7 : NC A A D := by subst h6; exact h5
    have h8 : A = A := «cn:equalityreflexive» A
    have h9 : CO D A A := Or.inr (Or.inr (Or.inl h8))
    have h10 : CO A A D := («lemma:collinearorder» D A A h9).2.1
    exact nc_co_false h7 h10
  have h12 : RR D B A := «lemma:8.2» A B D h1
  have h59 : RR D B C := by
    rcases h4 with h14 | h19 | h22 | h28 | h33 | h50
    · have h17 : RR D B C := by
        have hf : (¬(RR D B C)) → False := by
          intro h15
          have h16 : CO A B D := Or.inl h14
          exact nc_co_false h5 h16
        exact Classical.byContradiction hf
      exact h17
    · have h20 : RR D B C := by subst h19; exact h12
      exact h20
    · have h26 : RR D B C := by
        have hf : (¬(RR D B C)) → False := by
          intro h23
          have h24 : C = B := «lemma:equalitysymmetric» B C h22
          have h25 : NE C B := h3
          exact h25 h24
        exact Classical.byContradiction hf
      exact h26
    · have h29 : NE B A := «lemma:inequalitysymmetric» A B h11
      have h30 : RA B A C := «lemma:ray4» B C A (Or.inr (Or.inr (h28))) h29
      have h31 : RR D B C := «lemma:8.3» D B A C h12 h30
      exact h31
    · obtain ⟨E, h34⟩ := id h1
      have h35 : EE A B E B := h34.2.1
      have h36 : EE A D E D := h34.2.2.1
      have h37 : BE A B E := h34.1
      have h38 : NE B D := h34.2.2.2
      have h39 : BE E B A := «axiom:betweennesssymmetry» A B E h37
      have h40 : EE E B A B := «lemma:congruencesymmetric» A B E B h35
      have h41 : EE E D A D := «lemma:congruencesymmetric» A D E D h36
      have h42 : (BE E B A) ∧ (EE E B A B) ∧ (EE A D E D) ∧ (NE B D) := ⟨h39, h40, h36, h38⟩
      have h43 : RR E B D := ⟨A, h39, h40, h41, h38⟩
      have h44 : RR D B E := «lemma:8.2» E B D h43
      have h45 : BE A B E := «axiom:betweennesssymmetry» E B A h39
      have h46 : (BE A B C) ∧ (BE A B E) := ⟨h33, h37⟩
      have h47 : RA B E C := ⟨A, h33, h45⟩
      have h48 : RR D B C := «lemma:8.3» D B E C h44 h47
      exact h48
    · have h51 : BE B C A := «axiom:betweennesssymmetry» A C B h50
      have h52 : NE C B := («lemma:betweennotequal» A C B h50).1
      have h53 : NE B C := «lemma:inequalitysymmetric» C B h52
      have h54 : RA B C A := «lemma:ray4» B A C (Or.inr (Or.inr (h51))) h53
      have h55 : RR D B A := «lemma:8.2» A B D h1
      have h56 : RA B A C := «lemma:ray5» B C A h54
      have h57 : RR D B C := «lemma:8.3» D B A C h55 h56
      exact h57
  have h60 : RR C B D := «lemma:8.2» D B C h59
  exact h60

end Euclid
