import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_III_02converse
import EuclidAuto.L_collinear4
import EuclidAuto.L_nothreeoncircle
import EuclidAuto.L_planeseparation
import EuclidAuto.L_twosides
import EuclidAuto.L_twosidescqhelper
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosidescq» (F A B C D : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F D) (h4 : NE A B) (h5 : NE A C) (h6 : NE A D) (h7 : NE B C) (h8 : NE B D) (h9 : NE C D) (h10 : NE F A) :
    (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
  obtain ⟨J, h11⟩ := «postulate:Euclid3» F A h10
  have h13 : ON A J := ⟨F, A, F, h11, (show EE F A F A by bk), h10⟩
  have h15 : ON B J := ⟨F, A, F, h11, (show EE F B F A by bk), h10⟩
  have h17 : ON C J := ⟨F, A, F, h11, (show EE F C F A by bk), h10⟩
  have h19 : ON D J := ⟨F, A, F, h11, (show EE F D F A by bk), h10⟩
  have h28 : NC B D A := by
    have hf : (CO B D A) → False := by
      intro h25
      have h27 : D = A := «lemma:nothreeoncircle» J F F A B D A h11 h10 h15 h19 h13 (by bk) h8 (by bk)
      exact (show NE D A by bk) h27
    exact nc_of_not_co hf
  have h32 : NC B D C := by
    have hf : (CO B D C) → False := by
      intro h29
      have h31 : D = C := «lemma:nothreeoncircle» J F F A B D C h11 h10 h15 h19 h17 (by bk) h8 h7
      exact (show NE D C by bk) h31
    exact nc_of_not_co hf
  have h33 : (SS A C B D) ∨ (OS A B D C) := «lemma:twosides» B D A C h8 h5 h28 h32
  have h134 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
    rcases h33 with h35 | h125
    · obtain ⟨M, h36⟩ := «proposition:10» B D h8
      have h39 : IC M J := «proposition:III.02» J F F A B D M h11 h15 h19 (by bk)
      have h40 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M D by bk)))))
      have h46 : NE A M := by
        intro h42
        have h43 : BE B A D := by have hr := (show BE B M D by bk); subst h42; exact hr
        have h44 : CO B A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h43))))
        exact nc_co_false h28 (show CO B D A by bk)
      obtain ⟨K, R, h47⟩ := «postulate:line-circle» J F F A M A h11 h39 h46
      have h53 : EE F R F A := «axiom:circle-center-radius» J F F A R h11 (by bk)
      have h55 : OS A B D R := ⟨M, (show BE A M R by bk), (show CO B D M by bk), h28⟩
      have h57 : OS C B D R := «lemma:planeseparation» C A B D R (by bk) h55
      obtain ⟨V, h58⟩ := id h57
      have h61 : IC V J := «proposition:III.02» J F F A C R V h11 h17 (by bk) (by bk)
      have h62 : BE B V D := «lemma:III.02converse» J F F A B D V h11 h10 h15 h19 h8 (by bk) h61
      have h66 : NE R C := by
        intro h63
        have h64 : BE C V C := by have hr := (show BE C V R by bk); subst h63; exact hr
        have h65 : ¬(BE C V C) := «axiom:betweennessidentity» C V
        exact h65 h64
      have h69 : CO A M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A M R by bk)))))
      have h83 : NE R B := by
        intro h75
        have h76 : BE A M B := by have hr := (show BE A M R by bk); subst h75; exact hr
        have h77 : CO A M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h76))))
        have h81 : CO B A D := «lemma:collinear4» M B A D (by bk) (by bk) (by bk)
        exact nc_co_false h28 (show CO B D A by bk)
      have h91 : NE R D := by
        intro h84
        have h85 : BE A M D := by have hr := (show BE A M R by bk); subst h84; exact hr
        have h86 : CO A M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h85))))
        have h89 : CO D A B := «lemma:collinear4» M D A B (by bk) (by bk) (by bk)
        exact nc_co_false h28 (show CO B D A by bk)
      have h99 : NE M V := by
        intro h92
        have h93 : BE C M R := by have hr := (show BE C V R by bk); subst h92; exact hr
        have h94 : CO C M R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h93))))
        have h96 : CO R C A := «lemma:collinear4» M R C A (by bk) (by bk) (by bk)
        have h98 : R = C := «lemma:nothreeoncircle» J F F A A R C h11 h10 h13 (by bk) h17 (by bk) (by bk) h5
        exact h66 h98
      have h105 : (BE B M V) ∨ (BE B V M) := by
        have hf : (¬((BE B M V) ∨ (BE B V M))) → False := by
          intro h100
          have h101 : (¬(BE B M V)) ∧ (¬(BE B V M)) := ⟨fun h => h100 (Or.inl h), fun h => h100 (Or.inr (h))⟩
          have h104 : M = V := «axiom:connectivity» B M D V (by bk) h62 (by bk) (by bk)
          exact h99 h104
        exact Classical.byContradiction hf
      have h123 : (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) := by
        rcases h105 with h107 | h111
        · have h108 : CR A D B C := «lemma:twosidescqhelper» F A B C D R M V h1 h2 h3 (by bk) h10 h4 h6 h7 h8 h83 h66 (by bk) (by bk) (by bk) h107
          exact (show (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) by bk)
        · have h112 : BE V M D := «lemma:3.6a» B V M D h111 (by bk)
          have h115 : CR A B D C := «lemma:twosidescqhelper» F A D C B R M V h3 h2 h1 (by bk) h10 h6 h4 (by bk) (by bk) h91 h66 (by bk) (by bk) (by bk) (by bk)
          obtain ⟨X, h116⟩ := id h115
          have h120 : CR A B C D := ⟨X, (show BE A X B by bk), (show BE C X D by bk)⟩
          exact (show (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) by bk)
      exact h123
    · obtain ⟨X, h126⟩ := id h125
      have h129 : IC X J := «proposition:III.02» J F F A A C X h11 h13 h17 (by bk)
      have h130 : BE B X D := «lemma:III.02converse» J F F A B D X h11 h10 h15 h19 h8 (by bk) h129
      have h131 : CR A C B D := ⟨X, (show BE A X C by bk), h130⟩
      exact (show (CR A C B D) ∨ (CR A D B C) ∨ (CR A B C D) by bk)
  exact h134

end Euclid
