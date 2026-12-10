import EuclidLean.Basic
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthantransitive
import EuclidLean.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:midpointunique» (A B C D : 𝕄) (h1 : MI A B C) (h2 : MI A D C) :
    B = D := by
  have h3 : (BE A B C) ∧ (EE A B B C) := h1
  have h4 : (BE A D C) ∧ (EE A D D C) := h2
  have h5 : BE A B C := h3.1
  have h6 : BE A D C := h4.1
  have h7 : EE A B B C := h3.2
  have h8 : EE A D D C := h4.2
  have h9 : EE A B A B := «cn:congruencereflexive» A B
  have h28 : ¬(BE C D B) := by
    intro h10
    have h11 : BE B D C := «axiom:betweennesssymmetry» C D B h10
    have h12 : BE A B D := «axiom:innertransitivity» A B C D h5 h11
    have h13 : LT A B A D := ⟨B, h12, h9⟩
    have h14 : EE A D C D := («lemma:congruenceflip» A D D C h8).2.2
    have h15 : LT A B C D := «lemma:lessthancongruence» A B A D C D h13 h14
    have h16 : BE C D B := «axiom:betweennesssymmetry» B D C h11
    have h17 : EE C D C D := «cn:congruencereflexive» C D
    have h18 : LT C D C B := ⟨D, h16, h17⟩
    have h19 : LT A B C B := «lemma:lessthantransitive» A B C D C B h15 h18
    have h20 : EE C B B C := «cn:equalityreverse» C B
    have h21 : LT A B B C := «lemma:lessthancongruence» A B C B B C h19 h20
    have h22 : EE B C A B := «lemma:congruencesymmetric» A B B C h7
    have h23 : LT A B A B := «lemma:lessthancongruence» A B B C A B h21 h22
    obtain ⟨E, h24⟩ := id h23
    have h25 : BE A E B := h24.1
    have h26 : EE A E A B := h24.2
    have h27 : ¬(EE A E A B) := «lemma:partnotequalwhole» A E B h25
    exact h27 h26
  have h50 : ¬(BE C B D) := by
    intro h30
    have h31 : BE D B C := «axiom:betweennesssymmetry» C B D h30
    have h32 : BE A D B := «axiom:innertransitivity» A D C B h6 h31
    have h33 : EE A D A D := «cn:congruencereflexive» A D
    have h34 : LT A D A B := ⟨D, h32, h33⟩
    have h35 : EE A B B C := h3.2
    have h36 : EE A B C B := («lemma:congruenceflip» A B B C h35).2.2
    have h37 : LT A D C B := «lemma:lessthancongruence» A D A B C B h34 h36
    have h38 : BE C B D := «axiom:betweennesssymmetry» D B C h31
    have h39 : EE C B C B := «cn:congruencereflexive» C B
    have h40 : LT C B C D := ⟨B, h38, h39⟩
    have h41 : LT A D C D := «lemma:lessthantransitive» A D C B C D h37 h40
    have h42 : EE D C A D := «lemma:congruencesymmetric» A D D C h8
    have h43 : EE C D A D := («lemma:congruenceflip» D C A D h42).2.1
    have h44 : LT A D C D := h41
    have h45 : LT A D A D := «lemma:lessthancongruence» A D C D A D h44 h43
    obtain ⟨F, h46⟩ := id h45
    have h47 : BE A F D := h46.1
    have h48 : EE A F A D := h46.2
    have h49 : ¬(EE A F A D) := «lemma:partnotequalwhole» A F D h47
    exact h49 h48
  have h51 : BE C D A := «axiom:betweennesssymmetry» A D C h6
  have h52 : BE C B A := «axiom:betweennesssymmetry» A B C h5
  have h53 : B = D := «axiom:connectivity» C B A D h52 h51 h50 h28
  exact h53

end Euclid
