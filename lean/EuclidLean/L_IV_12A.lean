import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_III_31A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_lessthancongruence
import EuclidLean.L_trichotomy2
import EuclidLean.Prop05
import EuclidLean.Prop10
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.12A» (J K P Q A B C : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : EE B A B C) (h6 : NC A B C) :
    (OS A K B C) ∧ (NC A K B) := by
  have h7 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h8 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h3
  have h9 : EE K C P Q := «axiom:circle-center-radius» J K P Q C h1 h4
  have h10 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h11 : NE K B := «lemma:centernotoncircle» J K P Q B h1 h3
  have h12 : NE P Q := «axiom:nocollapse» K B P Q h11 h8
  have h13 : EE P Q K B := «lemma:congruencesymmetric» K B P Q h8
  have h14 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h7 h13
  have h15 : EE P Q K C := «lemma:congruencesymmetric» K C P Q h9
  have h16 : EE K A K C := «lemma:congruencetransitive» K A P Q K C h7 h15
  have h17 : EE K B K A := «lemma:congruencesymmetric» K A K B h14
  have h18 : NE A C := («lemma:NCdistinct» A B C h6).2.2.1
  obtain ⟨M, h19⟩ := «proposition:10» A C h18
  have h20 : BE A M C := h19.1
  have h21 : EE M A M C := h19.2
  have h22 : IC M J := «proposition:III.02» J K P Q A C M h1 h2 h4 h20
  have h23 : ¬(ON M J) := «lemma:insidenoton» J K P Q M h1 h22 h12
  have h28 : ¬(M = B) := by
    intro h24
    have h25 : B = M := «lemma:equalitysymmetric» M B h24
    have h26 : ON M J := by subst h24; exact h3
    have h27 : ¬(ON M J) := h23
    exact h27 h26
  have h29 : NE M B := h28
  have h30 : EE A M C M := («lemma:congruenceflip» M A M C h21).1
  have h31 : EE A B C B := («lemma:congruenceflip» B A B C h5).1
  have h32 : RR A M B := ⟨C, h20, h30, h31, h29⟩
  have h33 : EE A K C K := («lemma:congruenceflip» K A K C h16).1
  have h45 : CO K B M := by
    have hf : (¬(CO K B M)) → False := by
      intro h34
      have h39 : ¬(M = K) := by
        intro h35
        have h36 : K = M := «lemma:equalitysymmetric» M K h35
        have h37 : CO K B M := Or.inr (Or.inl h36)
        have h38 : ¬(CO K B M) := h34
        exact h38 h37
      have h40 : NE M K := h39
      have h41 : RR A M K := ⟨C, h20, h30, h33, h40⟩
      have h42 : CO M B K := «lemma:erectedperpendicularunique3» A M B K h32 h41
      have h43 : CO K B M := («lemma:collinearorder» M B K h42).2.2.2.2
      have h44 : ¬(CO K B M) := h34
      exact h44 h43
    exact Classical.byContradiction hf
  have h46 : NE A K := «lemma:inequalitysymmetric» K A h10
  have h47 : NE A B := («lemma:NCdistinct» A B C h6).1
  have h54 : ¬(BE A B K) := by
    intro h48
    have h49 : BE K B A := «axiom:betweennesssymmetry» A B K h48
    have h50 : EE K B K B := «cn:congruencereflexive» K B
    have h51 : LT K B K A := ⟨B, h49, h50⟩
    have h52 : LT K B K B := «lemma:lessthancongruence» K B K A K B h51 h14
    have h53 : ¬(LT K B K B) := «lemma:trichotomy2» K B K B h52
    exact h53 h52
  have h60 : ¬(BE K A B) := by
    intro h55
    have h56 : EE K A K A := «cn:congruencereflexive» K A
    have h57 : LT K A K B := ⟨A, h55, h56⟩
    have h58 : LT K A K A := «lemma:lessthancongruence» K A K B K A h57 h17
    have h59 : ¬(LT K A K A) := «lemma:trichotomy2» K A K A h58
    exact h59 h58
  have h73 : ¬(BE A K B) := by
    intro h61
    have h62 : NE C A := «lemma:inequalitysymmetric» A C h18
    have h63 : NE C B := («lemma:NCdistinct» A B C h6).2.2.2.2.1
    have h64 : RR A C B := «lemma:III.31A» J K P Q C A B h1 h4 h2 h3 h61 h62 h63
    have h65 : RR B C A := «lemma:8.2» A C B h64
    have h66 : NC B A C := («lemma:NCorder» A B C h6).1
    have h67 : TR B A C := h66
    have h68 : IS B A C := ⟨h67, h5⟩
    have h69 : EA B A C B C A := «proposition:05» B A C h68
    have h70 : RR B A C := «lemma:equaltorightisright» B C A B A C h65 h69
    have h71 : RR C A B := «lemma:8.2» B A C h70
    have h72 : ¬(RR B C A) := «lemma:8.7» C A B h71
    exact h72 h65
  have h74 : NC A K B := ⟨h46, h47, h11, h73, h54, h60⟩
  have h75 : NC K B A := («lemma:NCorder» A K B h74).2.1
  have h76 : OS A K B C := ⟨M, h20, h45, h75⟩
  have h77 : (OS A K B C) ∧ (NC A K B) := ⟨h76, h74⟩
  exact h77

end Euclid
