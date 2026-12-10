import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_differenceofparts
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extensionunique
import EuclidLean.L_interior5
import EuclidLean.L_partnotequalwhole
import EuclidLean.L_ray1

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:layoffunique» (A B C D : 𝕄) (h1 : RA A B C) (h2 : RA A B D) (h3 : EE A C A D) :
    C = D := by
  have h4 : EE A D A C := «lemma:congruencesymmetric» A C A D h3
  have h5 : (BE A C B) ∨ (B = C) ∨ (BE A B C) := «lemma:ray1» A B C h1
  have h6 : (BE A D B) ∨ (B = D) ∨ (BE A B D) := «lemma:ray1» A B D h2
  have h7 : EE A B A B := «cn:congruencereflexive» A B
  have h8 : EE C B C B := «cn:congruencereflexive» C B
  have h9 : EE A C A C := «cn:congruencereflexive» A C
  have h79 : C = D := by
    rcases h5 with h11 | h37 | h59
    · have h35 : C = D := by
        rcases h6 with h13 | h23 | h29
        · have h14 : EE C B D B := «lemma:differenceofparts» A C A D B B h3 h7 h11 h13
          have h15 : EE B C B D := («lemma:congruenceflip» C B D B h14).1
          have h16 : EE C C C D := «lemma:interior5» A C B A C B C D h11 h11 h9 h8 h3 h15
          have h17 : EE C D C C := «lemma:congruencesymmetric» C C C D h16
          have h21 : C = D := by
            have hf : (NE C D) → False := by
              intro h18
              have h19 : NE C C := «axiom:nocollapse» C D C C h18 h17
              have h20 : C = C := «cn:equalityreflexive» C
              exact h19 h20
            exact Classical.byContradiction hf
          exact h21
        · have h24 : BE A C D := by subst h23; exact h11
          have h27 : C = D := by
            have hf : (NE C D) → False := by
              intro h25
              have h26 : ¬(EE A C A D) := «lemma:partnotequalwhole» A C D h24
              exact h26 h3
            exact Classical.byContradiction hf
          exact h27
        · have h30 : BE A C D := «lemma:3.6b» A C B D h11 h29
          have h33 : C = D := by
            have hf : (NE C D) → False := by
              intro h31
              have h32 : ¬(EE A C A D) := «lemma:partnotequalwhole» A C D h30
              exact h32 h3
            exact Classical.byContradiction hf
          exact h33
      exact h35
    · have h38 : EE A B A D := by subst h37; exact h3
      have h39 : EE A D A B := «lemma:congruencesymmetric» A B A D h38
      have h57 : C = D := by
        rcases h6 with h41 | h46 | h51
        · have h44 : C = D := by
            have hf : (NE C D) → False := by
              intro h42
              have h43 : ¬(EE A D A B) := «lemma:partnotequalwhole» A D B h41
              exact h43 h39
            exact Classical.byContradiction hf
          exact h44
        · have h47 : C = B := «lemma:equalitysymmetric» B C h37
          have h48 : D = B := «lemma:equalitysymmetric» B D h46
          have h49 : C = D := «cn:equalitytransitive» C B D h47 h48
          exact h49
        · have h52 : BE A C D := by subst h37; exact h51
          have h55 : C = D := by
            have hf : (NE C D) → False := by
              intro h53
              have h54 : ¬(EE A C A D) := «lemma:partnotequalwhole» A C D h52
              exact h54 h3
            exact Classical.byContradiction hf
          exact h55
      exact h57
    · have h77 : C = D := by
        rcases h6 with h61 | h67 | h73
        · have h62 : BE A D C := «lemma:3.6b» A D B C h61 h59
          have h65 : C = D := by
            have hf : (NE C D) → False := by
              intro h63
              have h64 : ¬(EE A D A C) := «lemma:partnotequalwhole» A D C h62
              exact h64 h4
            exact Classical.byContradiction hf
          exact h65
        · have h68 : BE A D C := by subst h67; exact h59
          have h71 : C = D := by
            have hf : (NE C D) → False := by
              intro h69
              have h70 : ¬(EE A D A C) := «lemma:partnotequalwhole» A D C h68
              exact h70 h4
            exact Classical.byContradiction hf
          exact h71
        · have h74 : EE B C B D := «lemma:differenceofparts» A B A B C D h7 h3 h59 h73
          have h75 : C = D := «lemma:extensionunique» A B C D h59 h73 h74
          exact h75
      exact h77
  exact h79

end Euclid
