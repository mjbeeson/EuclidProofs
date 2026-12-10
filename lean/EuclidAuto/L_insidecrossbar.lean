import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_Pasch
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_samesidetransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insidecrossbar» (D C A B : 𝕄) (h1 : SS D C A B) (h2 : SS D B A C) :
    ∃ X, (CO A D X) ∧ (BE B X C) := by
  obtain ⟨W, U, V, h3⟩ := id h1
  obtain ⟨S, P, R, h6⟩ := id h2
  obtain ⟨K, h11⟩ := «lemma:extension» C A C A (by bk) (by bk)
  have h19 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h20 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h21 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h22 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h23 : CO A A B := Or.inl (show A = A by bk)
  have h24 : CO C A K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C A K by bk)))))
  have h27 : NC C K D := «lemma:NChelper» A C D C K (by bk) h19 (by bk) (by bk)
  have h28 : NC C K B := «lemma:NChelper» A C B C K (by bk) h19 (by bk) (by bk)
  have h32 : TR B C K := (show NC B C K by bk)
  have h33 : NC A K B := «lemma:NChelper» A C B A K (by bk) h20 (by bk) (by bk)
  obtain ⟨X, h35⟩ := «lemma:Pasch» B C K A D h32 (by bk) h27
  have h116 : (CO A D X) ∧ (BE B X C) := by
    rcases (show (BE B X C) ∨ (BE B X K) ∨ (X = B) by bk) with h39 | h42 | h109
    · exact (show (CO A D X) ∧ (BE B X C) by bk)
    · have h107 : (CO A D X) ∧ (BE B X C) := by
        have hf : (¬((CO A D X) ∧ (BE B X C))) → False := by
          intro h43
          have h49 : NE A X := by
            intro h44
            have h45 : BE B A K := by subst h44; exact h42
            have h46 : CO B A K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
            exact nc_co_false (show NC A K B by bk) (show CO A K B by bk)
          have h50 : (A = D) ∨ (A = X) ∨ (D = X) ∨ (BE D A X) ∨ (BE A D X) ∨ (BE A X D) := (show CO A D X by bk)
          have h93 : SS D X A B := by
            rcases h50 with h52 | h57 | h62 | h69 | h81 | h87
            · have h55 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h53
                  exact (show NE A D by bk) h52
                exact Classical.byContradiction hf
              exact h55
            · have h60 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h58
                  exact (show NE A X by bk) h57
                exact Classical.byContradiction hf
              exact h60
            · have h65 : RA A D X := «lemma:ray4» A X D (Or.inr (Or.inl (show X = D by bk))) (by bk)
              have h66 : SS D D A B := «lemma:samesidereflexive» A B D (by bk)
              have h67 : SS D X A B := «lemma:sameside2» D D A B A X h66 h23 h65
              exact h67
            · have h79 : SS D X A B := by
                have hf : (¬(SS D X A B)) → False := by
                  intro h70
                  have h71 : OS D A C X := ⟨A, h69, h20, (show NC A C D by bk)⟩
                  have h74 : RA K B X := «lemma:ray4» K X B (Or.inl (show BE K X B by bk)) (by bk)
                  have h75 : SS B B A C := «lemma:samesidereflexive» A C B (by bk)
                  have h76 : SS B X A C := «lemma:sameside2» B B A C K X h75 (by bk) h74
                  have h77 : SS D X A C := «lemma:samesidetransitive» D B A C X h2 h76
                  have h78 : ¬(OS D A C X) := «lemma:samenotopposite» D X A C h77
                  exact h78 h71
                exact Classical.byContradiction hf
              exact h79
            · have h83 : RA A D X := «lemma:ray4» A X D (Or.inr (Or.inr (h81))) (by bk)
              have h84 : SS D D A B := «lemma:samesidereflexive» A B D (by bk)
              have h85 : SS D X A B := «lemma:sameside2» D D A B A X h84 h23 h83
              exact h85
            · have h89 : RA A D X := «lemma:ray4» A X D (Or.inl h87) (by bk)
              have h90 : SS D D A B := «lemma:samesidereflexive» A B D (by bk)
              have h91 : SS D X A B := «lemma:sameside2» D D A B A X h90 h23 h89
              exact h91
          have h95 : RA B K X := «lemma:ray4» B X K (Or.inl h42) (by bk)
          have h96 : SS K K A B := «lemma:samesidereflexive» A B K (by bk)
          have h97 : SS K X A B := «lemma:sameside2» K K A B B X h96 h22 h95
          have h100 : OS K A B C := ⟨A, (show BE K A C by bk), h21, (show NC A B K by bk)⟩
          have h101 : OS X A B C := «lemma:planeseparation» X K A B C (by bk) h100
          have h102 : OS C A B X := «lemma:oppositesidesymmetric» X A B C h101
          have h103 : OS D A B X := «lemma:planeseparation» D C A B X h1 h102
          have h104 : OS X A B D := «lemma:oppositesidesymmetric» D A B X h103
          have h106 : ¬(OS X A B D) := «lemma:samenotopposite» X D A B (by bk)
          exact h106 h104
        exact Classical.byContradiction hf
      exact h107
    · have h114 : (CO A D X) ∧ (BE B X C) := by
        have hf : (¬((CO A D X) ∧ (BE B X C))) → False := by
          intro h110
          have h111 : CO A D B := by have hr := (show CO A D X by bk); subst h109; exact hr
          exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
        exact Classical.byContradiction hf
      exact h114
  exact ⟨X, h116⟩

end Euclid
