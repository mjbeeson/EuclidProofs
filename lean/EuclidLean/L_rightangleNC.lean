import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_doublereverse
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_midpointunique
import EuclidLean.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightangleNC» (A B C : 𝕄) (h1 : RR A B C) :
    NC A B C := by
  obtain ⟨D, h2⟩ := id h1
  have h3 : BE A B D := h2.1
  have h4 : EE A B D B := h2.2.1
  have h5 : EE A B B D := («lemma:congruenceflip» A B D B h4).2.2
  have h6 : EE A C D C := h2.2.2.1
  have h7 : NE B C := h2.2.2.2
  have h8 : MI A B D := ⟨h3, h5⟩
  have h13 : ¬(BE A C D) := by
    intro h9
    have h10 : EE A C C D := («lemma:congruenceflip» A C D C h6).2.2
    have h11 : MI A C D := ⟨h9, h10⟩
    have h12 : B = C := «lemma:midpointunique» A B D C h8 h11
    exact h7 h12
  have h14 : NE A B := («lemma:betweennotequal» A B D h3).2.1
  have h27 : NE C A := by
    intro h15
    have h16 : EE A C D C := h2.2.2.1
    have h17 : EE C C D C := by subst h15; exact h6
    have h18 : EE D C C C := «lemma:congruencesymmetric» C C D C h17
    have h22 : D = C := by
      have hf : (NE D C) → False := by
        intro h19
        have h20 : NE C C := «axiom:nocollapse» D C C C h19 h18
        have h21 : C = C := «cn:equalityreflexive» C
        exact h20 h21
      exact Classical.byContradiction hf
    have h23 : A = C := «lemma:equalitysymmetric» C A h15
    have h24 : D = A := «cn:equalitytransitive» D C A h22 h23
    have h25 : A = D := «lemma:equalitysymmetric» D A h24
    have h26 : NE A D := («lemma:betweennotequal» A B D h3).2.2
    exact h26 h25
  have h36 : NE C D := by
    intro h28
    have h29 : EE A C D C := h2.2.2.1
    have h30 : EE A C D D := by subst h28; exact h6
    have h34 : A = C := by
      have hf : (NE A C) → False := by
        intro h31
        have h32 : NE D D := «axiom:nocollapse» A C D D h31 h30
        have h33 : D = D := «cn:equalityreflexive» D
        exact h32 h33
      exact Classical.byContradiction hf
    have h35 : C = A := «lemma:equalitysymmetric» A C h34
    exact h27 h35
  have h40 : ¬(BE C A D) := by
    intro h37
    have h38 : EE C A C D := («lemma:congruenceflip» A C D C h6).1
    have h39 : ¬(EE C A C D) := «lemma:partnotequalwhole» C A D h37
    exact h39 h38
  have h45 : ¬(BE A D C) := by
    intro h41
    have h42 : BE C D A := «axiom:betweennesssymmetry» A D C h41
    have h43 : EE C D C A := («lemma:doublereverse» A C D C h6).1
    have h44 : ¬(EE C D C A) := «lemma:partnotequalwhole» C D A h42
    exact h44 h43
  have h85 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h46
      have h47 : CO A B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h48 : CO B A C := («lemma:collinearorder» A B C h46).1
      have h49 : CO B A D := («lemma:collinearorder» A B D h47).1
      have h50 : NE B A := «lemma:inequalitysymmetric» A B h14
      have h51 : CO A C D := «lemma:collinear4» B A C D h48 h49 h50
      have h52 : (A = C) ∨ (A = D) ∨ (C = D) ∨ (BE C A D) ∨ (BE A C D) ∨ (BE A D C) := h51
      have h84 : NC A B C := by
        rcases h52 with h54 | h59 | h64 | h69 | h74 | h79
        · have h57 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h55
              have h56 : NE A C := «lemma:inequalitysymmetric» C A h27
              exact h56 h54
            exact nc_of_not_co hf
          exact h57
        · have h62 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h60
              have h61 : NE A D := («lemma:betweennotequal» A B D h3).2.2
              exact h61 h59
            exact nc_of_not_co hf
          exact h62
        · have h67 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h65
              have h66 : NE C D := h36
              exact h66 h64
            exact nc_of_not_co hf
          exact h67
        · have h72 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h70
              have h71 : ¬(BE C A D) := h40
              exact h71 h69
            exact nc_of_not_co hf
          exact h72
        · have h77 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h75
              have h76 : ¬(BE A C D) := h13
              exact h76 h74
            exact nc_of_not_co hf
          exact h77
        · have h82 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h80
              have h81 : ¬(BE A D C) := h45
              exact h81 h79
            exact nc_of_not_co hf
          exact h82
      exact nc_co_false h84 h46
    exact nc_of_not_co hf
  exact h85

end Euclid
