import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_III_02converse
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_nothreeoncircle
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_twosides
import EuclidLean.L_twosidescqhelper
import EuclidLean.Prop10
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosidescq» (F A B C D : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F D) (h4 : NE A B) (h5 : NE A C) (h6 : NE A D) (h7 : NE B C) (h8 : NE B D) (h9 : NE C D) (h10 : NE F A) :
    (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
  obtain ⟨J, h11⟩ := «postulate:Euclid3» F A h10
  have h12 : EE F A F A := «cn:congruencereflexive» F A
  have h13 : ON A J := ⟨F, A, F, h11, h12, h10⟩
  have h14 : EE F B F A := «lemma:congruencesymmetric» F A F B h1
  have h15 : ON B J := ⟨F, A, F, h11, h14, h10⟩
  have h16 : EE F C F A := «lemma:congruencesymmetric» F A F C h2
  have h17 : ON C J := ⟨F, A, F, h11, h16, h10⟩
  have h18 : EE F D F A := «lemma:congruencesymmetric» F A F D h3
  have h19 : ON D J := ⟨F, A, F, h11, h18, h10⟩
  have h20 : NE B A := «lemma:inequalitysymmetric» A B h4
  have h21 : NE D A := «lemma:inequalitysymmetric» A D h6
  have h22 : NE D B := «lemma:inequalitysymmetric» B D h8
  have h23 : NE C B := «lemma:inequalitysymmetric» B C h7
  have h24 : NE D C := «lemma:inequalitysymmetric» C D h9
  have h28 : NC B D A := by
    have hf : (CO B D A) → False := by
      intro h25
      have h26 : CO A B D := («lemma:collinearorder» B D A h25).2.2.1
      have h27 : D = A := «lemma:nothreeoncircle» J F F A B D A h11 h10 h15 h19 h13 h26 h8 h20
      exact h21 h27
    exact nc_of_not_co hf
  have h32 : NC B D C := by
    have hf : (CO B D C) → False := by
      intro h29
      have h30 : CO C B D := («lemma:collinearorder» B D C h29).2.2.1
      have h31 : D = C := «lemma:nothreeoncircle» J F F A B D C h11 h10 h15 h19 h17 h30 h8 h7
      exact h24 h31
    exact nc_of_not_co hf
  have h33 : (SS A C B D) ∨ (OS A B D C) := «lemma:twosides» B D A C h8 h5 h28 h32
  have h134 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
    rcases h33 with h35 | h125
    · obtain ⟨M, h36⟩ := «proposition:10» B D h8
      have h37 : BE B M D := h36.1
      have h38 : EE M B M D := h36.2
      have h39 : IC M J := «proposition:III.02» J F F A B D M h11 h15 h19 h37
      have h40 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
      have h41 : CO B D M := («lemma:collinearorder» B M D h40).2.2.2.1
      have h46 : NE A M := by
        intro h42
        have h43 : BE B A D := by subst h42; exact h37
        have h44 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43))))
        have h45 : CO B D A := («lemma:collinearorder» B A D h44).2.2.2.1
        exact nc_co_false h28 h45
      obtain ⟨K, R, h47⟩ := «postulate:line-circle» J F F A M A h11 h39 h46
      have h48 : CO A M K := h47.1
      have h49 : BE A M R := h47.2.1
      have h50 : ON K J := h47.2.2.1
      have h51 : ON R J := h47.2.2.2.1
      have h52 : BE K M R := h47.2.2.2.2
      have h53 : EE F R F A := «axiom:circle-center-radius» J F F A R h11 h51
      have h54 : EE F A F R := «lemma:congruencesymmetric» F R F A h53
      have h55 : OS A B D R := ⟨M, h49, h41, h28⟩
      have h56 : SS C A B D := («lemma:samesidesymmetric» A C B D h35).1
      have h57 : OS C B D R := «lemma:planeseparation» C A B D R h56 h55
      obtain ⟨V, h58⟩ := id h57
      have h59 : BE C V R := h58.1
      have h60 : CO B D V := h58.2.1
      have h61 : IC V J := «proposition:III.02» J F F A C R V h11 h17 h51 h59
      have h62 : BE B V D := «lemma:III.02converse» J F F A B D V h11 h10 h15 h19 h8 h60 h61
      have h66 : NE R C := by
        intro h63
        have h64 : BE C V C := by subst h63; exact h59
        have h65 : ¬(BE C V C) := «axiom:betweennessidentity» C V
        exact h65 h64
      have h67 : NE M R := («lemma:betweennotequal» K M R h52).1
      have h68 : NE A R := («lemma:betweennotequal» A M R h49).2.2
      have h69 : CO A M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h49))))
      have h70 : CO M R A := («lemma:collinearorder» A M R h69).2.1
      have h71 : NE B M := («lemma:betweennotequal» B M D h37).2.1
      have h72 : NE M B := «lemma:inequalitysymmetric» B M h71
      have h73 : NE M D := («lemma:betweennotequal» B M D h37).1
      have h74 : NE D M := «lemma:inequalitysymmetric» M D h73
      have h83 : NE R B := by
        intro h75
        have h76 : BE A M B := by subst h75; exact h49
        have h77 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
        have h78 : CO M B A := («lemma:collinearorder» A M B h77).2.1
        have h79 : CO M B D := («lemma:collinearorder» B M D h40).1
        have h80 : NE M B := «lemma:inequalitysymmetric» B M h71
        have h81 : CO B A D := «lemma:collinear4» M B A D h78 h79 h80
        have h82 : CO B D A := («lemma:collinearorder» B A D h81).2.2.2.1
        exact nc_co_false h28 h82
      have h91 : NE R D := by
        intro h84
        have h85 : BE A M D := by subst h84; exact h49
        have h86 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h85))))
        have h87 : CO M D A := («lemma:collinearorder» A M D h86).2.1
        have h88 : CO M D B := («lemma:collinearorder» B M D h40).2.1
        have h89 : CO D A B := «lemma:collinear4» M D A B h87 h88 h73
        have h90 : CO B D A := («lemma:collinearorder» D A B h89).2.2.1
        exact nc_co_false h28 h90
      have h99 : NE M V := by
        intro h92
        have h93 : BE C M R := by subst h92; exact h59
        have h94 : CO C M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h93))))
        have h95 : CO M R C := («lemma:collinearorder» C M R h94).2.1
        have h96 : CO R C A := «lemma:collinear4» M R C A h95 h70 h67
        have h97 : CO C A R := («lemma:collinearorder» R C A h96).2.1
        have h98 : R = C := «lemma:nothreeoncircle» J F F A A R C h11 h10 h13 h51 h17 h97 h68 h5
        exact h66 h98
      have h105 : (BE B M V) ∨ (BE B V M) := by
        have hf : (¬((BE B M V) ∨ (BE B V M))) → False := by
          intro h100
          have h101 : (¬(BE B M V)) ∧ (¬(BE B V M)) := ⟨fun h => h100 (Or.inl h), fun h => h100 (Or.inr (h))⟩
          have h102 : ¬(BE B M V) := h101.1
          have h103 : ¬(BE B V M) := h101.2
          have h104 : M = V := «axiom:connectivity» B M D V h37 h62 h102 h103
          exact h99 h104
        exact Classical.byContradiction hf
      have h123 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
        rcases h105 with h107 | h111
        · have h108 : CR A D B C := «lemma:twosidescqhelper» F A B C D R M V h1 h2 h3 h54 h10 h4 h6 h7 h8 h83 h66 h37 h49 h59 h107
          have h109 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := Or.inr (Or.inl h108)
          exact h109
        · have h112 : BE V M D := «lemma:3.6a» B V M D h111 h37
          have h113 : BE D M V := «axiom:betweennesssymmetry» V M D h112
          have h114 : BE D M B := «axiom:betweennesssymmetry» B M D h37
          have h115 : CR A B D C := «lemma:twosidescqhelper» F A D C B R M V h3 h2 h1 h54 h10 h6 h4 h24 h22 h91 h66 h114 h49 h59 h113
          obtain ⟨X, h116⟩ := id h115
          have h117 : BE A X B := h116.1
          have h118 : BE D X C := h116.2
          have h119 : BE C X D := «axiom:betweennesssymmetry» D X C h118
          have h120 : CR A B C D := ⟨X, h117, h119⟩
          have h121 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := Or.inr (Or.inr (h120))
          exact h121
      exact h123
    · obtain ⟨X, h126⟩ := id h125
      have h127 : BE A X C := h126.1
      have h128 : CO B D X := h126.2.1
      have h129 : IC X J := «proposition:III.02» J F F A A C X h11 h13 h17 h127
      have h130 : BE B X D := «lemma:III.02converse» J F F A B D X h11 h10 h15 h19 h8 h128 h129
      have h131 : CR A C B D := ⟨X, h127, h130⟩
      have h132 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := Or.inl h131
      exact h132
  exact h134

end Euclid
