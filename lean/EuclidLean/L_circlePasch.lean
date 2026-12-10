import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_3_6c
import EuclidLean.L_III_02converse
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_nothreeoncircle
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:circlePasch» (F A B C P Q E : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F P) (h4 : EE F A F Q) (h5 : NE A B) (h6 : NE A C) (h7 : NE B C) (h8 : NE P Q) (h9 : BE B E C) (h10 : BE P E Q) (h11 : NE A P) (h12 : NE A Q) (h13 : NE P B) (h14 : NE P C) (h15 : NE Q B) (h16 : NE Q C) :
    (CR P Q A B) ∨ (CR P Q A C) := by
  have h24 : NE F A := by
    intro h17
    have h18 : A = F := «lemma:equalitysymmetric» F A h17
    have h19 : A = A := «cn:equalityreflexive» A
    have h20 : EE F A F B := h1
    have h21 : EE A A A B := by subst h17; exact h1
    have h22 : EE A B A A := «lemma:congruencesymmetric» A A A B h21
    have h23 : NE A A := «axiom:nocollapse» A B A A h5 h22
    exact h23 h19
  obtain ⟨J, h25⟩ := «postulate:Euclid3» F A h24
  have h26 : EE F A F A := «cn:congruencereflexive» F A
  have h27 : ON A J := ⟨F, A, F, h25, h26, h24⟩
  have h28 : EE F B F A := «lemma:congruencesymmetric» F A F B h1
  have h29 : ON B J := ⟨F, A, F, h25, h28, h24⟩
  have h30 : EE F C F A := «lemma:congruencesymmetric» F A F C h2
  have h31 : ON C J := ⟨F, A, F, h25, h30, h24⟩
  have h32 : EE F P F A := «lemma:congruencesymmetric» F A F P h3
  have h33 : ON P J := ⟨F, A, F, h25, h32, h24⟩
  have h34 : EE F Q F A := «lemma:congruencesymmetric» F A F Q h4
  have h35 : ON Q J := ⟨F, A, F, h25, h34, h24⟩
  have h36 : NE Q P := «lemma:inequalitysymmetric» P Q h8
  have h37 : NE C P := «lemma:inequalitysymmetric» P C h14
  have h38 : NE B P := «lemma:inequalitysymmetric» P B h13
  have h39 : NE B Q := «lemma:inequalitysymmetric» Q B h15
  have h40 : NE E Q := («lemma:betweennotequal» P E Q h10).1
  have h41 : NE P E := («lemma:betweennotequal» P E Q h10).2.1
  have h42 : NE E P := «lemma:inequalitysymmetric» P E h41
  have h43 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h44 : CO E P Q := («lemma:collinearorder» P E Q h43).1
  have h45 : CO E Q P := («lemma:collinearorder» P E Q h43).2.1
  have h52 : (CR A C Q P) ∨ (CR A Q C P) ∨ (CR A P Q C) := by
    have hf : (¬((CR A C Q P) ∨ (CR A Q C P) ∨ (CR A P Q C))) → False := by
      intro h46
      have h47 : (¬(CR A C Q P)) ∧ (¬(CR A Q C P)) ∧ (¬(CR A P Q C)) := ⟨fun h => h46 (Or.inl h), fun h => h46 (Or.inr (Or.inl h)), fun h => h46 (Or.inr (Or.inr (h)))⟩
      have h48 : ¬(CR A C Q P) := h47.1
      have h49 : ¬(CR A Q C P) := h47.2.1
      have h50 : ¬(CR A P Q C) := h47.2.2
      have h51 : CR A C Q P := «postulate:cyclicquad» F A Q C P h4 h2 h3 h12 h6 h11 h16 h36 h37 h24 h50 h49
      exact h48 h51
    exact Classical.byContradiction hf
  have h125 : (CR P Q A B) ∨ (CR P Q A C) := by
    rcases h52 with h54 | h62 | h94
    · obtain ⟨M, h55⟩ := id h54
      have h56 : BE A M C := h55.1
      have h57 : BE Q M P := h55.2
      have h58 : BE P M Q := «axiom:betweennesssymmetry» Q M P h57
      have h59 : CR P Q A C := ⟨M, h58, h56⟩
      have h60 : (CR P Q A B) ∨ (CR P Q A C) := Or.inr (h59)
      exact h60
    · obtain ⟨M, h63⟩ := id h62
      have h64 : BE A M Q := h63.1
      have h65 : BE C M P := h63.2
      have h66 : BE Q M A := «axiom:betweennesssymmetry» A M Q h64
      have h67 : BE Q E P := «axiom:betweennesssymmetry» P E Q h10
      have h71 : NC Q P C := by
        have hf : (CO Q P C) → False := by
          intro h68
          have h69 : CO C P Q := («lemma:collinearorder» Q P C h68).2.2.2.2
          have h70 : Q = C := «lemma:nothreeoncircle» J F F A P Q C h25 h24 h33 h35 h31 h69 h8 h14
          exact h16 h70
        exact nc_of_not_co hf
      obtain ⟨D, h72⟩ := «postulate:Pasch-inner» Q E P C M h67 h65 h71
      have h73 : BE Q D M := h72.1
      have h74 : BE C D E := h72.2
      have h75 : BE E D C := «axiom:betweennesssymmetry» C D E h74
      have h76 : BE B E D := «lemma:3.6c» B E C D h9 h75
      have h77 : BE Q D A := «lemma:3.6b» Q D M A h73 h66
      have h80 : NC Q A B := by
        have hf : (CO Q A B) → False := by
          intro h78
          have h79 : B = Q := «lemma:nothreeoncircle» J F F A A B Q h25 h24 h27 h29 h35 h78 h5 h12
          exact h39 h79
        exact nc_of_not_co hf
      obtain ⟨G, h81⟩ := «postulate:Pasch-outer» B E D Q A h76 h77 h80
      have h82 : BE B G A := h81.1
      have h83 : BE Q E G := h81.2
      have h84 : IC G J := «proposition:III.02» J F F A B A G h25 h29 h27 h82
      have h85 : CO Q E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h83))))
      have h86 : CO E Q G := («lemma:collinearorder» Q E G h85).1
      have h87 : CO Q P G := «lemma:collinear4» E Q P G h45 h86 h40
      have h88 : CO P Q G := («lemma:collinearorder» Q P G h87).1
      have h89 : BE P G Q := «lemma:III.02converse» J F F A P Q G h25 h24 h33 h35 h8 h88 h84
      have h90 : BE A G B := «axiom:betweennesssymmetry» B G A h82
      have h91 : CR P Q A B := ⟨G, h89, h90⟩
      have h92 : (CR P Q A B) ∨ (CR P Q A C) := Or.inl h91
      exact h92
    · obtain ⟨M, h95⟩ := id h94
      have h96 : BE A M P := h95.1
      have h97 : BE Q M C := h95.2
      have h98 : BE P M A := «axiom:betweennesssymmetry» A M P h96
      have h99 : BE C M Q := «axiom:betweennesssymmetry» Q M C h97
      have h103 : NC P Q C := by
        have hf : (CO P Q C) → False := by
          intro h100
          have h101 : CO C Q P := («lemma:collinearorder» P Q C h100).2.2.2.2
          have h102 : P = C := «lemma:nothreeoncircle» J F F A Q P C h25 h24 h35 h33 h31 h101 h36 h16
          exact h14 h102
        exact nc_of_not_co hf
      obtain ⟨D, h104⟩ := «postulate:Pasch-inner» P E Q C M h10 h99 h103
      have h105 : BE P D M := h104.1
      have h106 : BE C D E := h104.2
      have h107 : BE E D C := «axiom:betweennesssymmetry» C D E h106
      have h108 : BE B E D := «lemma:3.6c» B E C D h9 h107
      have h109 : BE P D A := «lemma:3.6b» P D M A h105 h98
      have h112 : NC P A B := by
        have hf : (CO P A B) → False := by
          intro h110
          have h111 : B = P := «lemma:nothreeoncircle» J F F A A B P h25 h24 h27 h29 h33 h110 h5 h11
          exact h38 h111
        exact nc_of_not_co hf
      obtain ⟨G, h113⟩ := «postulate:Pasch-outer» B E D P A h108 h109 h112
      have h114 : BE B G A := h113.1
      have h115 : BE P E G := h113.2
      have h116 : IC G J := «proposition:III.02» J F F A B A G h25 h29 h27 h114
      have h117 : CO P E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h115))))
      have h118 : CO E P G := («lemma:collinearorder» P E G h117).1
      have h119 : CO P Q G := «lemma:collinear4» E P Q G h44 h118 h42
      have h120 : BE P G Q := «lemma:III.02converse» J F F A P Q G h25 h24 h33 h35 h8 h119 h116
      have h121 : BE A G B := «axiom:betweennesssymmetry» B G A h114
      have h122 : CR P Q A B := ⟨G, h120, h121⟩
      have h123 : (CR P Q A B) ∨ (CR P Q A C) := Or.inl h122
      exact h123
  exact h125

end Euclid
