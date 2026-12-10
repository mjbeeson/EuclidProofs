import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_collinearorder
import EuclidLean.L_outerconnectivity

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinear4» (A B C D : 𝕄) (h1 : CO A B C) (h2 : CO A B D) (h3 : NE A B) :
    CO B C D := by
  have h140 : CO B C D := by
    have hor : (B = C) ∨ (B = D) ∨ (C = D) ∨ (A = C) ∨ (A = D) ∨ ((NE B C) ∧ (NE B D) ∧ (NE C D) ∧ (NE A C) ∧ (NE A D)) := Classical.byCases (fun h : B = C => Or.inl h) (fun n0 => Classical.byCases (fun h : B = D => Or.inr (Or.inl h)) (fun n1 => Classical.byCases (fun h : C = D => Or.inr (Or.inr (Or.inl h))) (fun n2 => Classical.byCases (fun h : A = C => Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun n3 => Classical.byCases (fun h : A = D => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun n4 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨n0, n1, n2, n3, n4⟩))))))))))
    rcases hor with h5 | h8 | h11 | h14 | h19 | h24
    · have h6 : CO B C D := Or.inl h5
      exact h6
    · have h9 : CO B C D := Or.inr (Or.inl h8)
      exact h9
    · have h12 : CO B C D := Or.inr (Or.inr (Or.inl h11))
      exact h12
    · have h15 : CO A B D := h2
      have h16 : CO C B D := by subst h14; exact h2
      have h17 : CO B C D := («lemma:collinearorder» C B D h16).1
      exact h17
    · have h20 : CO A B C := h1
      have h21 : CO D B C := by subst h19; exact h1
      have h22 : CO B C D := («lemma:collinearorder» D B C h21).2.1
      exact h22
    · have h25 : NE B C := h24.1
      have h26 : NE B D := h24.2.1
      have h27 : NE A C := h24.2.2.2.1
      have h28 : NE A D := h24.2.2.2.2
      have h29 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h1
      have h30 : (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := Or.elim h29 (fun h => False.elim (h3 h)) (fun h => Or.elim h (fun h => False.elim (h27 h)) (fun h => Or.elim h (fun h => False.elim (h25 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
      have h138 : CO B C D := by
        rcases h30 with h32 | h73 | h105
        · have h33 : CO A B D := h2
          have h34 : (A = B) ∨ (A = D) ∨ (B = D) ∨ (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := h33
          have h35 : (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := Or.elim h34 (fun h => False.elim (h3 h)) (fun h => Or.elim h (fun h => False.elim (h28 h)) (fun h => Or.elim h (fun h => False.elim (h26 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
          have h71 : CO B C D := by
            rcases h35 with h37 | h58 | h64
            · have h56 : CO B C D := by
                have hf : (NC B C D) → False := by
                  intro h38
                  have h41 : ¬(BE B C D) := by
                    intro h39
                    have h40 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h39))))
                    exact nc_co_false h38 h40
                  have h44 : ¬(BE A C D) := by
                    intro h42
                    have h43 : BE B C D := «lemma:3.5b» B A D C h37 h42
                    exact h41 h43
                  have h54 : CO B D C := by
                    have hf : (NC B D C) → False := by
                      intro h45
                      have h50 : ¬(BE A D C) := by
                        intro h46
                        have h47 : BE B D C := «lemma:3.5b» B A C D h32 h46
                        have h48 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
                        have h49 : NC B D C := h45
                        exact nc_co_false h49 h48
                      have h51 : C = D := «lemma:outerconnectivity» B A C D h32 h37 h44 h50
                      have h52 : CO B C D := Or.inr (Or.inr (Or.inl h51))
                      have h53 : CO B D C := («lemma:collinearorder» B C D h52).2.2.2.1
                      exact nc_co_false h45 h53
                    exact co_of_not_nc hf
                  have h55 : CO B C D := («lemma:collinearorder» B D C h54).2.2.2.1
                  exact nc_co_false h38 h55
                exact co_of_not_nc hf
              exact h56
            · have h59 : BE D B A := «axiom:betweennesssymmetry» A B D h58
              have h60 : BE D B C := «lemma:3.7b» D B A C h59 h32
              have h61 : CO D B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
              have h62 : CO B C D := («lemma:collinearorder» D B C h61).2.1
              exact h62
            · have h65 : BE B D A := «axiom:betweennesssymmetry» A D B h64
              have h66 : BE B A C := h32
              have h67 : BE B D C := «lemma:3.6b» B D A C h65 h66
              have h68 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h67))))
              have h69 : CO B C D := («lemma:collinearorder» B D C h68).2.2.2.1
              exact h69
          exact h71
        · have h74 : CO A B D := h2
          have h75 : (A = B) ∨ (A = D) ∨ (B = D) ∨ (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := h74
          have h76 : (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := Or.elim h75 (fun h => False.elim (h3 h)) (fun h => Or.elim h (fun h => False.elim (h28 h)) (fun h => Or.elim h (fun h => False.elim (h26 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
          have h103 : CO B C D := by
            rcases h76 with h78 | h84 | h98
            · have h79 : BE D A B := «axiom:betweennesssymmetry» B A D h78
              have h80 : BE D B C := «lemma:3.7a» D A B C h79 h73
              have h81 : CO D B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h80))))
              have h82 : CO B C D := («lemma:collinearorder» D B C h81).2.1
              exact h82
            · have h96 : CO B C D := by
                have hf : (NC B C D) → False := by
                  intro h85
                  have h88 : ¬(BE B C D) := by
                    intro h86
                    have h87 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h86))))
                    exact nc_co_false h85 h87
                  have h93 : ¬(BE B D C) := by
                    intro h89
                    have h90 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h89))))
                    have h91 : CO B C D := («lemma:collinearorder» B D C h90).2.2.2.1
                    have h92 : NC B C D := h85
                    exact nc_co_false h92 h91
                  have h94 : C = D := «lemma:outerconnectivity» A B C D h73 h84 h88 h93
                  have h95 : CO B C D := Or.inr (Or.inr (Or.inl h94))
                  exact nc_co_false h85 h95
                exact co_of_not_nc hf
              exact h96
            · have h99 : BE D B C := «lemma:3.6a» A D B C h98 h73
              have h100 : CO D B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h99))))
              have h101 : CO B C D := («lemma:collinearorder» D B C h100).2.1
              exact h101
          exact h103
        · have h106 : CO A B D := h2
          have h107 : (A = B) ∨ (A = D) ∨ (B = D) ∨ (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := h106
          have h108 : (BE B A D) ∨ (BE A B D) ∨ (BE A D B) := Or.elim h107 (fun h => False.elim (h3 h)) (fun h => Or.elim h (fun h => False.elim (h28 h)) (fun h => Or.elim h (fun h => False.elim (h26 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
          have h136 : CO B C D := by
            rcases h108 with h110 | h116 | h121
            · have h111 : BE D A B := «axiom:betweennesssymmetry» B A D h110
              have h112 : BE D C B := «lemma:3.5b» D A B C h111 h105
              have h113 : BE B C D := «axiom:betweennesssymmetry» D C B h112
              have h114 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h113))))
              exact h114
            · have h117 : BE A C B := h105
              have h118 : BE C B D := «lemma:3.6a» A C B D h117 h116
              have h119 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inl h118)))
              exact h119
            · have h134 : CO B C D := by
                have hf : (NC B C D) → False := by
                  intro h122
                  have h131 : BE B D C := by
                    have hf : (¬(BE B D C)) → False := by
                      intro h123
                      have h129 : BE B C D := by
                        have hf : (¬(BE B C D)) → False := by
                          intro h124
                          have h125 : BE B C A := «axiom:betweennesssymmetry» A C B h105
                          have h126 : BE B D A := «axiom:betweennesssymmetry» A D B h121
                          have h127 : C = D := «axiom:connectivity» B C A D h125 h126 h124 h123
                          have h128 : NE C D := h24.2.2.1
                          exact h128 h127
                        exact Classical.byContradiction hf
                      have h130 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h129))))
                      exact nc_co_false h122 h130
                    exact Classical.byContradiction hf
                  have h132 : CO B D C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h131))))
                  have h133 : CO B C D := («lemma:collinearorder» B D C h132).2.2.2.1
                  exact nc_co_false h122 h133
                exact co_of_not_nc hf
              exact h134
          exact h136
      exact h138
  exact h140

end Euclid
