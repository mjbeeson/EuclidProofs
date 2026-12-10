import EuclidAuto.Basic
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_ray4
import EuclidAuto.L_samesideflip
import EuclidAuto.Prop07
import EuclidAuto.Prop26A
import EuclidAuto.Prop39A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:39» (A B C D : 𝕄) (h1 : TR A B C) (h2 : TR D B C) (h3 : SS A D B C) (h4 : ET A B C D B C) (h5 : NE A D) :
    PR A D B C := by
  have h7 : SS A D C B := «lemma:samesideflip» A D B C h3
  have h9 : NC A B C := h1
  have h10 : NC D B C := h2
  have h22 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h23 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h24 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h25 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h26 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h27 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h90 : PR A D B C := by
    have hf : (¬(PR A D B C)) → False := by
      intro h29
      have h35 : ¬(AO C B D C B A) := by
        intro h30
        obtain ⟨M, h31⟩ := «lemma:crossbar2» C B D A C A h30 (by bk) h22 h23
        have h34 : PR A D B C := «proposition:39A» A B C D M h1 h4 (by bk) (by bk)
        exact h29 h34
      have h43 : ¬(AO C B A C B D) := by
        intro h36
        obtain ⟨M, h37⟩ := «lemma:crossbar2» C B A D C D h36 h3 h22 h24
        have h40 : ET D B C A B C := «axiom:ETsymmetric» A B C D B C h4
        have h41 : PR D A B C := «proposition:39A» D B C A M h2 h40 (by bk) (by bk)
        exact h29 (show PR A D B C by bk)
      have h48 : EA C B D C B A := by
        have hf : (¬(EA C B D C B A)) → False := by
          intro h44
          have h47 : AO C B D C B A := «lemma:angletrichotomy2» C B D C B A (by bk) (by bk) h44 h43
          exact h35 h47
        exact Classical.byContradiction hf
      have h50 : TR A C B := (show NC A C B by bk)
      have h52 : TR D C B := (show NC D C B by bk)
      have h53 : SS A D C B := «lemma:samesideflip» A D B C h3
      have h54 : ET A B C D C B := («axiom:ETpermutation» A B C D B C h4).2.1
      have h55 : ET D C B A B C := «axiom:ETsymmetric» A B C D C B h54
      have h56 : ET D C B A C B := («axiom:ETpermutation» D C B A B C h55).2.1
      have h57 : ET A C B D C B := «axiom:ETsymmetric» D C B A C B h56
      have h65 : ¬(AO B C D B C A) := by
        intro h58
        obtain ⟨M, h59⟩ := «lemma:crossbar2» B C D A B A h58 (by bk) h25 h26
        have h63 : PR A D C B := «proposition:39A» A C B D M (by bk) h57 (by bk) (by bk)
        exact h29 (show PR A D B C by bk)
      have h73 : ¬(AO B C A B C D) := by
        intro h66
        obtain ⟨M, h67⟩ := «lemma:crossbar2» B C A D B D h66 h53 h25 h27
        have h70 : ET D C B A C B := «axiom:ETsymmetric» A C B D C B h57
        have h71 : PR D A C B := «proposition:39A» D C B A M h52 h70 (by bk) (by bk)
        exact h29 (show PR A D B C by bk)
      have h78 : EA B C D B C A := by
        have hf : (¬(EA B C D B C A)) → False := by
          intro h74
          have h77 : AO B C D B C A := «lemma:angletrichotomy2» B C D B C A (by bk) (by bk) h74 h73
          exact h65 h77
        exact Classical.byContradiction hf
      have h81 : EA D B C A B C := «lemma:equalanglesflip» C B D C B A h48
      have h83 : (EE A B D B) ∧ (EE A C D C) ∧ (EA B A C B D C) := «proposition:26A» A B C D B C h1 h2 (by bk) (by bk) (by bk)
      have h88 : A = D := «proposition:07» B C A D (by bk) (by bk) (by bk) (by bk)
      exact (show NE A D by bk) h88
    exact Classical.byContradiction hf
  exact h90

end Euclid
