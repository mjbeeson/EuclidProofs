import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_Pasch
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insidecrossbar» (D C A B : 𝕄) (h1 : SS D C A B) (h2 : SS D B A C) :
    ∃ X, (CO A D X) ∧ (BE B X C) := by
  obtain ⟨W, U, V, h3⟩ := id h1
  have h4 : NC A B D := h3.2.2.2.2.1
  have h5 : NC A B C := h3.2.2.2.2.2
  obtain ⟨S, P, R, h6⟩ := id h2
  have h7 : NC A C D := h6.2.2.2.2.1
  have h8 : NC A C B := h6.2.2.2.2.2
  have h9 : NE A D := («lemma:NCdistinct» A C D h7).2.2.1
  have h10 : NE C A := («lemma:NCdistinct» A C B h8).2.2.2.1
  obtain ⟨K, h11⟩ := «lemma:extension» C A C A h10 h10
  have h12 : BE C A K := h11.1
  have h13 : EE A K C A := h11.2
  have h14 : NE C K := («lemma:betweennotequal» C A K h12).2.2
  have h15 : NE A K := («lemma:betweennotequal» C A K h12).1
  have h16 : C = C := «cn:equalityreflexive» C
  have h17 : A = A := «cn:equalityreflexive» A
  have h18 : B = B := «cn:equalityreflexive» B
  have h19 : CO A C C := Or.inr (Or.inr (Or.inl h16))
  have h20 : CO A C A := Or.inr (Or.inl h17)
  have h21 : CO A B A := Or.inr (Or.inl h17)
  have h22 : CO A B B := Or.inr (Or.inr (Or.inl h18))
  have h23 : CO A A B := Or.inl h17
  have h24 : CO C A K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
  have h25 : CO A C K := («lemma:collinearorder» C A K h24).1
  have h26 : CO A K C := («lemma:collinearorder» C A K h24).2.1
  have h27 : NC C K D := «lemma:NChelper» A C D C K h7 h19 h25 h14
  have h28 : NC C K B := «lemma:NChelper» A C B C K h8 h19 h25 h14
  have h29 : NC B C K := («lemma:NCorder» C K B h28).2.2.1
  have h30 : NE K B := («lemma:NCdistinct» C K B h28).2.1
  have h31 : NE B K := («lemma:NCdistinct» B C K h29).2.2.1
  have h32 : TR B C K := h29
  have h33 : NC A K B := «lemma:NChelper» A C B A K h8 h20 h25 h15
  have h34 : NC A B K := («lemma:NCorder» A K B h33).2.2.2.1
  obtain ⟨X, h35⟩ := «lemma:Pasch» B C K A D h32 h12 h27
  have h36 : CO A D X := h35.1
  have h37 : (BE B X C) ∨ (BE B X K) ∨ (X = B) := h35.2
  have h116 : (CO A D X) ∧ (BE B X C) := by
    rcases h37 with h39 | h42 | h109
    · have h40 : (CO A D X) ∧ (BE B X C) := ⟨h36, h39⟩
      exact h40
    · have h107 : (CO A D X) ∧ (BE B X C) := by
        have hf : (¬((CO A D X) ∧ (BE B X C))) → False := by
          intro h43
          have h49 : NE A X := by
            intro h44
            have h45 : BE B A K := by subst h44; exact h42
            have h46 : CO B A K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
            have h47 : CO A K B := («lemma:collinearorder» B A K h46).2.1
            have h48 : NC A K B := h33
            exact nc_co_false h48 h47
          have h50 : (A = D) ∨ (A = X) ∨ (D = X) ∨ (BE D A X) ∨ (BE A D X) ∨ (BE A X D) := h36
          have h93 : SS D X A B := by
            rcases h50 with h52 | h57 | h62 | h69 | h81 | h87
            · have h55 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h53
                  have h54 : NE A D := h9
                  exact h54 h52
                exact Classical.byContradiction hf
              exact h55
            · have h60 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h58
                  have h59 : NE A X := h49
                  exact h59 h57
                exact Classical.byContradiction hf
              exact h60
            · have h63 : X = D := «lemma:equalitysymmetric» D X h62
              have h64 : (BE A X D) ∨ (X = D) ∨ (BE A D X) := Or.inr (Or.inl h63)
              have h65 : RA A D X := «lemma:ray4» A X D (Or.inr (Or.inl h63)) h9
              have h66 : SS D D A B := «lemma:samesidereflexive» A B D h4
              have h67 : SS D X A B := «lemma:sameside2» D D A B A X h66 h23 h65
              exact h67
            · have h79 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h70
                  have h71 : OS D A C X := ⟨A, h69, h20, h7⟩
                  have h72 : BE K X B := «axiom:betweennesssymmetry» B X K h42
                  have h73 : (BE K X B) ∨ (X = B) ∨ (BE K B X) := Or.inl h72
                  have h74 : RA K B X := «lemma:ray4» K X B (Or.inl h72) h30
                  have h75 : SS B B A C := «lemma:samesidereflexive» A C B h8
                  have h76 : SS B X A C := «lemma:sameside2» B B A C K X h75 h26 h74
                  have h77 : SS D X A C := «lemma:samesidetransitive» D B A C X h2 h76
                  have h78 : ¬(OS D A C X) := «lemma:samenotopposite» D X A C h77
                  exact h78 h71
                exact Classical.byContradiction hf
              exact h79
            · have h82 : (BE A X D) ∨ (X = D) ∨ (BE A D X) := Or.inr (Or.inr (h81))
              have h83 : RA A D X := «lemma:ray4» A X D (Or.inr (Or.inr (h81))) h9
              have h84 : SS D D A B := «lemma:samesidereflexive» A B D h4
              have h85 : SS D X A B := «lemma:sameside2» D D A B A X h84 h23 h83
              exact h85
            · have h88 : (BE A X D) ∨ (X = D) ∨ (BE A D X) := Or.inl h87
              have h89 : RA A D X := «lemma:ray4» A X D (Or.inl h87) h9
              have h90 : SS D D A B := «lemma:samesidereflexive» A B D h4
              have h91 : SS D X A B := «lemma:sameside2» D D A B A X h90 h23 h89
              exact h91
          have h94 : (BE B X K) ∨ (X = K) ∨ (BE B K X) := Or.inl h42
          have h95 : RA B K X := «lemma:ray4» B X K (Or.inl h42) h31
          have h96 : SS K K A B := «lemma:samesidereflexive» A B K h34
          have h97 : SS K X A B := «lemma:sameside2» K K A B B X h96 h22 h95
          have h98 : SS X K A B := («lemma:samesidesymmetric» K X A B h97).1
          have h99 : BE K A C := «axiom:betweennesssymmetry» C A K h12
          have h100 : OS K A B C := ⟨A, h99, h21, h34⟩
          have h101 : OS X A B C := «lemma:planeseparation» X K A B C h98 h100
          have h102 : OS C A B X := «lemma:oppositesidesymmetric» X A B C h101
          have h103 : OS D A B X := «lemma:planeseparation» D C A B X h1 h102
          have h104 : OS X A B D := «lemma:oppositesidesymmetric» D A B X h103
          have h105 : SS X D A B := («lemma:samesidesymmetric» D X A B h93).1
          have h106 : ¬(OS X A B D) := «lemma:samenotopposite» X D A B h105
          exact h106 h104
        exact Classical.byContradiction hf
      exact h107
    · have h114 : (CO A D X) ∧ (BE B X C) := by
        have hf : (¬((CO A D X) ∧ (BE B X C))) → False := by
          intro h110
          have h111 : CO A D B := by subst h109; exact h36
          have h112 : CO A B D := («lemma:collinearorder» A D B h111).2.2.2.1
          have h113 : NC A B D := h3.2.2.2.2.1
          exact nc_co_false h113 h112
        exact Classical.byContradiction hf
      exact h114
  exact ⟨X, h116⟩

end Euclid
