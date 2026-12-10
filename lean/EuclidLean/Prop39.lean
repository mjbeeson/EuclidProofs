import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angletrichotomy2
import EuclidLean.L_crossbar2
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_ray4
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop07
import EuclidLean.Prop26A
import EuclidLean.Prop39A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:39» (A B C D : 𝕄) (h1 : TR A B C) (h2 : TR D B C) (h3 : SS A D B C) (h4 : ET A B C D B C) (h5 : NE A D) :
    PR A D B C := by
  have h6 : SS D A B C := («lemma:samesidesymmetric» A D B C h3).1
  have h7 : SS A D C B := «lemma:samesideflip» A D B C h3
  have h8 : SS D A C B := («lemma:samesidesymmetric» A D C B h7).1
  have h9 : NC A B C := h1
  have h10 : NC D B C := h2
  have h11 : NE A B := («lemma:NCdistinct» A B C h9).1
  have h12 : NE B D := («lemma:NCdistinct» D B C h10).2.2.2.1
  have h13 : NE B A := «lemma:inequalitysymmetric» A B h11
  have h14 : NE B C := («lemma:NCdistinct» D B C h10).2.1
  have h15 : NE C A := («lemma:NCdistinct» A B C h9).2.2.2.2.2
  have h16 : NE C B := («lemma:NCdistinct» D B C h10).2.2.2.2.1
  have h17 : NE C D := («lemma:NCdistinct» D B C h10).2.2.2.2.2
  have h18 : A = A := «cn:equalityreflexive» A
  have h19 : C = C := «cn:equalityreflexive» C
  have h20 : B = B := «cn:equalityreflexive» B
  have h21 : D = D := «cn:equalityreflexive» D
  have h22 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h19)) h14
  have h23 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h18)) h13
  have h24 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h21)) h12
  have h25 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h20)) h16
  have h26 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h18)) h15
  have h27 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h21)) h17
  have h90 : PR A D B C := by
    have hf : (¬(PR A D B C)) → False := by
      intro h29
      have h35 : ¬(AO C B D C B A) := by
        intro h30
        obtain ⟨M, h31⟩ := «lemma:crossbar2» C B D A C A h30 h6 h22 h23
        have h32 : BE A M C := h31.1
        have h33 : RA B D M := h31.2
        have h34 : PR A D B C := «proposition:39A» A B C D M h1 h4 h32 h33
        exact h29 h34
      have h43 : ¬(AO C B A C B D) := by
        intro h36
        obtain ⟨M, h37⟩ := «lemma:crossbar2» C B A D C D h36 h3 h22 h24
        have h38 : BE D M C := h37.1
        have h39 : RA B A M := h37.2
        have h40 : ET D B C A B C := «axiom:ETsymmetric» A B C D B C h4
        have h41 : PR D A B C := «proposition:39A» D B C A M h2 h40 h38 h39
        have h42 : PR A D B C := («lemma:parallelflip» D A B C h41).1
        exact h29 h42
      have h48 : EA C B D C B A := by
        have hf : (¬(EA C B D C B A)) → False := by
          intro h44
          have h45 : NC C B A := («lemma:NCorder» A B C h9).2.2.2.2
          have h46 : NC C B D := («lemma:NCorder» D B C h10).2.2.2.2
          have h47 : AO C B D C B A := «lemma:angletrichotomy2» C B D C B A h46 h45 h44 h43
          exact h35 h47
        exact Classical.byContradiction hf
      have h49 : NC A C B := («lemma:NCorder» A B C h9).2.2.2.1
      have h50 : TR A C B := h49
      have h51 : NC D C B := («lemma:NCorder» D B C h10).2.2.2.1
      have h52 : TR D C B := h51
      have h53 : SS A D C B := «lemma:samesideflip» A D B C h3
      have h54 : ET A B C D C B := («axiom:ETpermutation» A B C D B C h4).2.1
      have h55 : ET D C B A B C := «axiom:ETsymmetric» A B C D C B h54
      have h56 : ET D C B A C B := («axiom:ETpermutation» D C B A B C h55).2.1
      have h57 : ET A C B D C B := «axiom:ETsymmetric» D C B A C B h56
      have h65 : ¬(AO B C D B C A) := by
        intro h58
        obtain ⟨M, h59⟩ := «lemma:crossbar2» B C D A B A h58 h8 h25 h26
        have h60 : BE A M B := h59.1
        have h61 : RA C D M := h59.2
        have h62 : TR A C B := h50
        have h63 : PR A D C B := «proposition:39A» A C B D M h62 h57 h60 h61
        have h64 : PR A D B C := («lemma:parallelflip» A D C B h63).2.1
        exact h29 h64
      have h73 : ¬(AO B C A B C D) := by
        intro h66
        obtain ⟨M, h67⟩ := «lemma:crossbar2» B C A D B D h66 h53 h25 h27
        have h68 : BE D M B := h67.1
        have h69 : RA C A M := h67.2
        have h70 : ET D C B A C B := «axiom:ETsymmetric» A C B D C B h57
        have h71 : PR D A C B := «proposition:39A» D C B A M h52 h70 h68 h69
        have h72 : PR A D B C := («lemma:parallelflip» D A C B h71).2.2
        exact h29 h72
      have h78 : EA B C D B C A := by
        have hf : (¬(EA B C D B C A)) → False := by
          intro h74
          have h75 : NC B C A := («lemma:NCorder» A B C h9).2.1
          have h76 : NC B C D := («lemma:NCorder» D B C h10).2.1
          have h77 : AO B C D B C A := «lemma:angletrichotomy2» B C D B C A h76 h75 h74 h73
          exact h65 h77
        exact Classical.byContradiction hf
      have h79 : EA B C A B C D := «lemma:equalanglessymmetric» B C D B C A h78
      have h80 : EE B C B C := «cn:congruencereflexive» B C
      have h81 : EA D B C A B C := «lemma:equalanglesflip» C B D C B A h48
      have h82 : EA A B C D B C := «lemma:equalanglessymmetric» D B C A B C h81
      have h83 : (EE A B D B) ∧ (EE A C D C) ∧ (EA B A C B D C) := «proposition:26A» A B C D B C h1 h2 h82 h79 h80
      have h84 : EE A B D B := h83.1
      have h85 : EE A C D C := h83.2.1
      have h86 : SS A D B C := h3
      have h87 : NE B C := («lemma:NCdistinct» D B C h10).2.1
      have h88 : A = D := «proposition:07» B C A D h87 h84 h85 h86
      have h89 : NE A D := h5
      exact h89 h88
    exact Classical.byContradiction hf
  exact h90

end Euclid
