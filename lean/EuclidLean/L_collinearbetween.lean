import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearbetween» (A E B C F D H : 𝕄) (h1 : CO A E B) (h2 : CO C F D) (h3 : NE A B) (h4 : NE C D) (h5 : NE A E) (h6 : NE F D) (h7 : ¬(ME A B C D)) (h8 : BE A H D) (h9 : CO E F H) :
    BE E H F := by
  have h22 : NE H E := by
    intro h10
    have h11 : CO A E B := h1
    have h12 : CO A H B := by subst h10; exact h1
    have h13 : CO H A B := («lemma:collinearorder» A H B h12).1
    have h14 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
    have h15 : CO H A D := («lemma:collinearorder» A H D h14).1
    have h16 : NE A H := («lemma:betweennotequal» A H D h8).2.1
    have h17 : NE H A := «lemma:inequalitysymmetric» A H h16
    have h18 : CO A B D := «lemma:collinear4» H A B D h13 h15 h17
    have h19 : D = D := «cn:equalityreflexive» D
    have h20 : CO C D D := Or.inr (Or.inr (Or.inl h19))
    have h21 : ME A B C D := ⟨D, h3, h4, h18, h20⟩
    exact h7 h21
  have h33 : NE H F := by
    intro h23
    have h24 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
    have h25 : CO A F D := by subst h23; exact h24
    have h26 : CO F D A := («lemma:collinearorder» A F D h25).2.1
    have h27 : CO F D C := («lemma:collinearorder» C F D h2).2.1
    have h28 : CO D A C := «lemma:collinear4» F D A C h26 h27 h6
    have h29 : CO C D A := («lemma:collinearorder» D A C h28).2.2.1
    have h30 : A = A := «cn:equalityreflexive» A
    have h31 : CO A B A := Or.inr (Or.inl h30)
    have h32 : ME A B C D := ⟨A, h3, h4, h31, h29⟩
    exact h7 h32
  have h61 : ¬(BE E F H) := by
    intro h34
    have h35 : BE D H A := «axiom:betweennesssymmetry» A H D h8
    have h45 : NC D A E := by
      have hf : (CO D A E) → False := by
        intro h36
        have h37 : CO E A B := («lemma:collinearorder» A E B h1).1
        have h38 : CO E A D := («lemma:collinearorder» D A E h36).2.2.2.2
        have h39 : NE E A := «lemma:inequalitysymmetric» A E h5
        have h40 : CO A B D := «lemma:collinear4» E A B D h37 h38 h39
        have h41 : D = D := «cn:equalityreflexive» D
        have h42 : CO C D D := Or.inr (Or.inr (Or.inl h41))
        have h43 : (NE A B) ∧ (NE C D) ∧ (CO A B D) ∧ (CO C D D) := ⟨h3, h4, h40, h42⟩
        have h44 : ME A B C D := ⟨D, h3, h4, h40, h42⟩
        exact h7 h44
      exact nc_of_not_co hf
    obtain ⟨Q, h46⟩ := «postulate:Pasch-outer» E F H D A h34 h35 h45
    have h47 : BE E Q A := h46.1
    have h48 : BE D F Q := h46.2
    have h49 : CO E Q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h47))))
    have h50 : CO D F Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h48))))
    have h51 : CO E A Q := («lemma:collinearorder» E Q A h49).2.2.2.1
    have h52 : CO E A B := («lemma:collinearorder» A E B h1).1
    have h53 : NE E A := «lemma:inequalitysymmetric» A E h5
    have h54 : CO A Q B := «lemma:collinear4» E A Q B h51 h52 h53
    have h55 : CO A B Q := («lemma:collinearorder» A Q B h54).2.2.2.1
    have h56 : CO F D Q := («lemma:collinearorder» D F Q h50).1
    have h57 : CO F D C := («lemma:collinearorder» C F D h2).2.1
    have h58 : CO D Q C := «lemma:collinear4» F D Q C h56 h57 h6
    have h59 : CO C D Q := («lemma:collinearorder» D Q C h58).2.2.1
    have h60 : ME A B C D := ⟨Q, h3, h4, h55, h59⟩
    exact h7 h60
  have h90 : ¬(BE F E H) := by
    intro h62
    have h63 : BE A H D := h8
    have h73 : NC A D F := by
      have hf : (CO A D F) → False := by
        intro h64
        have h65 : CO F D C := («lemma:collinearorder» C F D h2).2.1
        have h66 : CO F D A := («lemma:collinearorder» A D F h64).2.2.2.2
        have h67 : CO D C A := «lemma:collinear4» F D C A h65 h66 h6
        have h68 : CO C D A := («lemma:collinearorder» D C A h67).1
        have h69 : A = A := «cn:equalityreflexive» A
        have h70 : CO A B A := Or.inr (Or.inl h69)
        have h71 : (NE A B) ∧ (NE C D) ∧ (CO A B A) ∧ (CO C D A) := ⟨h3, h4, h70, h68⟩
        have h72 : ME A B C D := ⟨A, h3, h4, h70, h68⟩
        exact h7 h72
      exact nc_of_not_co hf
    obtain ⟨R, h74⟩ := «postulate:Pasch-outer» F E H A D h62 h63 h73
    have h75 : BE F R D := h74.1
    have h76 : BE A E R := h74.2
    have h77 : CO F R D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h75))))
    have h78 : CO A E R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
    have h79 : CO F D R := («lemma:collinearorder» F R D h77).2.2.2.1
    have h80 : CO F D C := («lemma:collinearorder» C F D h2).2.1
    have h81 : CO D R C := «lemma:collinear4» F D R C h79 h80 h6
    have h82 : CO C D R := («lemma:collinearorder» D R C h81).2.2.1
    have h83 : CO E A R := («lemma:collinearorder» A E R h78).1
    have h84 : CO E A B := («lemma:collinearorder» A E B h1).1
    have h85 : NE A E := («lemma:betweennotequal» A E R h76).2.1
    have h86 : NE E A := «lemma:inequalitysymmetric» A E h85
    have h87 : CO A R B := «lemma:collinear4» E A R B h83 h84 h86
    have h88 : CO A B R := («lemma:collinearorder» A R B h87).2.2.2.1
    have h89 : ME A B C D := ⟨R, h3, h4, h88, h82⟩
    exact h7 h89
  have h96 : NE E F := by
    intro h91
    have h92 : CO C D F := («lemma:collinearorder» C F D h2).2.2.2.1
    have h93 : CO A B E := («lemma:collinearorder» A E B h1).2.2.2.1
    have h94 : CO A B F := by subst h91; exact h93
    have h95 : ME A B C D := ⟨F, h3, h4, h94, h92⟩
    exact h7 h95
  have h97 : CO E F H := h9
  have h98 : (E = F) ∨ (E = H) ∨ (F = H) ∨ (BE F E H) ∨ (BE E F H) ∨ (BE E H F) := h97
  have h127 : BE E H F := by
    rcases h98 with h100 | h105 | h110 | h115 | h120 | h125
    · have h103 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h101
          have h102 : NE E F := h96
          exact h102 h100
        exact Classical.byContradiction hf
      exact h103
    · have h108 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h106
          have h107 : NE E H := «lemma:inequalitysymmetric» H E h22
          exact h107 h105
        exact Classical.byContradiction hf
      exact h108
    · have h113 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h111
          have h112 : NE F H := «lemma:inequalitysymmetric» H F h33
          exact h112 h110
        exact Classical.byContradiction hf
      exact h113
    · have h118 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h116
          have h117 : ¬(BE F E H) := h90
          exact h117 h115
        exact Classical.byContradiction hf
      exact h118
    · have h123 : BE E H F := by
        have hf : (¬(BE E H F)) → False := by
          intro h121
          have h122 : ¬(BE E F H) := h61
          exact h122 h120
        exact Classical.byContradiction hf
      exact h123
    · exact h125
  exact h127

end Euclid
