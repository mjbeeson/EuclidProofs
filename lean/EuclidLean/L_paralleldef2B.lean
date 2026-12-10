import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelcollinear
import EuclidLean.L_tarskiparallelflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paralleldef2B» (A B C D : 𝕄) (h1 : PR A B C D) :
    TP A B C D := by
  obtain ⟨a, b, c, d, e, h2⟩ := id h1
  have h3 : CO A B b := h2.2.2.2.1
  have h4 : NE a b := h2.2.2.2.2.1
  have h5 : CO C D c := h2.2.2.2.2.2.1
  have h6 : CO C D d := h2.2.2.2.2.2.2.1
  have h7 : NE c d := h2.2.2.2.2.2.2.2.1
  have h8 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
  have h9 : NE A B := h2.1
  have h10 : NE C D := h2.2.1
  have h11 : BE a e d := h2.2.2.2.2.2.2.2.2.2.1
  have h12 : BE c e b := h2.2.2.2.2.2.2.2.2.2.2
  have h13 : NE b a := «lemma:inequalitysymmetric» a b h4
  have h14 : NE e b := («lemma:betweennotequal» c e b h12).1
  have h50 : ¬(ME a b C D) := by
    intro h15
    obtain ⟨R, h16⟩ := id h15
    have h17 : CO a b R := h16.2.2.1
    have h18 : CO C D R := h16.2.2.2
    have h19 : CO b a R := («lemma:collinearorder» a b R h17).1
    have h20 : CO A B a := h2.2.2.1
    have h21 : CO A B b := h2.2.2.2.1
    have h22 : CO B a b := «lemma:collinear4» A B a b h20 h21 h9
    have h23 : CO b a B := («lemma:collinearorder» B a b h22).2.2.2.2
    have h24 : CO a B R := «lemma:collinear4» b a B R h23 h19 h13
    have h25 : CO a B A := («lemma:collinearorder» A B a h20).2.2.2.2
    have h45 : CO A B R := by
      have hor : (NE a B) ∨ (a = B) := Classical.byCases (fun h : NE a B => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
      rcases hor with h27 | h31
      · have h28 : CO B R A := «lemma:collinear4» a B R A h24 h25 h27
        have h29 : CO A B R := («lemma:collinearorder» B R A h28).2.2.1
        exact h29
      · have h32 : CO B A a := («lemma:collinearorder» A B a h20).1
        have h33 : CO B A b := («lemma:collinearorder» A B b h21).1
        have h34 : NE B A := «lemma:inequalitysymmetric» A B h9
        have h35 : CO A a b := «lemma:collinear4» B A a b h32 h33 h34
        have h36 : CO b a A := («lemma:collinearorder» A a b h35).2.2.2.2
        have h37 : CO b a R := h19
        have h38 : CO a A R := «lemma:collinear4» b a A R h36 h37 h13
        have h39 : CO a A B := («lemma:collinearorder» A B a h20).2.2.1
        have h40 : NE A a := by subst h31; exact h9
        have h41 : NE a A := «lemma:inequalitysymmetric» A a h40
        have h42 : CO A R B := «lemma:collinear4» a A R B h38 h39 h41
        have h43 : CO A B R := («lemma:collinearorder» A R B h42).2.2.2.1
        exact h43
    have h46 : CO C D R := h16.2.2.2
    have h47 : (NE A B) ∧ (NE C D) ∧ (CO A B R) ∧ (CO C D R) := ⟨h9, h10, h45, h18⟩
    have h48 : ME A B C D := ⟨R, h9, h10, h45, h46⟩
    have h49 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
    exact h49 h48
  obtain ⟨P, h51⟩ := «lemma:extension» e b e b h14 h14
  have h52 : BE e b P := h51.1
  have h53 : BE P b e := «axiom:betweennesssymmetry» e b P h52
  have h54 : BE b e c := «axiom:betweennesssymmetry» c e b h12
  have h55 : BE P b c := «lemma:3.7b» P b e c h53 h54
  have h56 : BE c b P := «axiom:betweennesssymmetry» P b c h55
  have h99 : NC a d P := by
    have hf : (CO a d P) → False := by
      intro h57
      have h58 : CO a e d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
      have h59 : CO a d e := («lemma:collinearorder» a e d h58).2.2.2.1
      have h60 : NE a d := («lemma:betweennotequal» a e d h11).2.2
      have h61 : CO d P e := «lemma:collinear4» a d P e h57 h59 h60
      have h62 : CO e P d := («lemma:collinearorder» d P e h61).2.2.2.2
      have h63 : CO e b P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))
      have h64 : CO e P b := («lemma:collinearorder» e b P h63).2.2.2.1
      have h65 : NE e P := («lemma:betweennotequal» e b P h52).2.2
      have h66 : CO P d b := «lemma:collinear4» e P d b h62 h64 h65
      have h67 : CO d P b := («lemma:collinearorder» P d b h66).1
      have h68 : CO d P a := («lemma:collinearorder» a d P h57).2.1
      have h89 : NE d P := by
        intro h69
        have h70 : CO c b P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
        have h71 : CO c b d := by subst h69; exact h70
        have h72 : CO b e c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
        have h73 : CO c b e := («lemma:collinearorder» b e c h72).2.2.1
        have h74 : NE c b := («lemma:betweennotequal» c b P h56).2.1
        have h75 : CO b d e := «lemma:collinear4» c b d e h71 h73 h74
        have h76 : CO d e a := («lemma:collinearorder» a d e h59).2.1
        have h77 : CO d e b := («lemma:collinearorder» b d e h75).2.1
        have h78 : NE e d := («lemma:betweennotequal» a e d h11).1
        have h79 : NE d e := «lemma:inequalitysymmetric» e d h78
        have h80 : CO e a b := «lemma:collinear4» d e a b h76 h77 h79
        have h81 : CO a e d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
        have h82 : CO e a d := («lemma:collinearorder» a e d h81).1
        have h83 : NE a e := («lemma:betweennotequal» a e d h11).2.1
        have h84 : NE e a := «lemma:inequalitysymmetric» a e h83
        have h85 : CO a b d := «lemma:collinear4» e a b d h80 h82 h84
        have h86 : CO C D d := h2.2.2.2.2.2.2.1
        have h87 : ME a b C D := ⟨d, h4, h10, h85, h86⟩
        have h88 : ¬(ME a b C D) := h50
        exact h88 h87
      have h90 : CO P b a := «lemma:collinear4» d P b a h67 h68 h89
      have h91 : CO P b c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h55))))
      have h92 : NE b P := («lemma:betweennotequal» c b P h56).1
      have h93 : NE P b := «lemma:inequalitysymmetric» b P h92
      have h94 : CO b a c := «lemma:collinear4» P b a c h90 h91 h93
      have h95 : CO b a c := h94
      have h96 : CO a b c := («lemma:collinearorder» b a c h95).1
      have h97 : ME a b C D := ⟨c, h4, h10, h96, h5⟩
      have h98 : ¬(ME a b C D) := h50
      exact h98 h97
    exact nc_of_not_co hf
  obtain ⟨M, h100⟩ := «postulate:Pasch-outer» P b e a d h53 h11 h99
  have h101 : BE P M d := h100.1
  have h102 : BE a b M := h100.2
  have h103 : BE P b c := «axiom:betweennesssymmetry» c b P h56
  have h104 : CO a b M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h102))))
  have h105 : CO A B a := h2.2.2.1
  have h106 : CO A B b := h2.2.2.2.1
  have h107 : CO B a b := «lemma:collinear4» A B a b h105 h106 h9
  have h108 : CO b a B := («lemma:collinearorder» B a b h107).2.2.2.2
  have h109 : CO b a M := («lemma:collinearorder» a b M h104).1
  have h110 : NE b a := «lemma:inequalitysymmetric» a b h4
  have h111 : CO a B M := «lemma:collinear4» b a B M h108 h109 h110
  have h112 : CO a B A := («lemma:collinearorder» A B a h105).2.2.2.2
  have h129 : CO A B M := by
    have hor : (NE a B) ∨ (a = B) := Classical.byCases (fun h : NE a B => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h114 | h118
    · have h115 : CO B M A := «lemma:collinear4» a B M A h111 h112 h114
      have h116 : CO A B M := («lemma:collinearorder» B M A h115).2.2.1
      exact h116
    · have h119 : NE A a := by subst h118; exact h9
      have h120 : CO A a b := by subst h118; exact h3
      have h121 : CO b a A := («lemma:collinearorder» A a b h120).2.2.2.2
      have h122 : CO b a M := h109
      have h123 : CO a A M := «lemma:collinear4» b a A M h121 h122 h110
      have h124 : CO a A B := («lemma:collinearorder» A B a h105).2.2.1
      have h125 : NE a A := «lemma:inequalitysymmetric» A a h119
      have h126 : CO A M B := «lemma:collinear4» a A M B h123 h124 h125
      have h127 : CO A B M := («lemma:collinearorder» A M B h126).2.2.2.1
      exact h127
  have h130 : BE c b P := «axiom:betweennesssymmetry» P b c h103
  have h131 : BE d M P := «axiom:betweennesssymmetry» P M d h101
  have h134 : NC A B c := by
    have hf : (CO A B c) → False := by
      intro h132
      have h133 : ME A B C D := ⟨c, h9, h10, h132, h5⟩
      exact h8 h133
    exact nc_of_not_co hf
  have h137 : NC A B d := by
    have hf : (CO A B d) → False := by
      intro h135
      have h136 : ME A B C D := ⟨d, h9, h10, h135, h6⟩
      exact h8 h136
    exact nc_of_not_co hf
  have h138 : (CO A B b) ∧ (CO A B M) ∧ (BE c b P) ∧ (BE d M P) ∧ (NC A B c) ∧ (NC A B d) := ⟨h3, h129, h56, h131, h134, h137⟩
  have h139 : SS c d A B := ⟨P, b, M, h106, h129, h130, h131, h134, h137⟩
  have h156 : ¬(ME A B c d) := by
    intro h140
    obtain ⟨R, h141⟩ := id h140
    have h142 : CO A B R := h141.2.2.1
    have h143 : CO C D c := h2.2.2.2.2.2.1
    have h144 : CO C D d := h2.2.2.2.2.2.2.1
    have h145 : CO D c d := «lemma:collinear4» C D c d h143 h144 h10
    have h146 : CO D C c := («lemma:collinearorder» C D c h143).1
    have h147 : CO D C d := («lemma:collinearorder» C D d h144).1
    have h148 : NE D C := «lemma:inequalitysymmetric» C D h10
    have h149 : CO C c d := «lemma:collinear4» D C c d h146 h147 h148
    have h150 : CO c d C := («lemma:collinearorder» C c d h149).2.1
    have h151 : CO c d D := («lemma:collinearorder» D c d h145).2.1
    have h152 : CO c d R := h141.2.2.2
    have h153 : CO C D R := «lemma:collinear5» c d C D R h7 h150 h151 h152
    have h154 : ME A B C D := ⟨R, h9, h10, h142, h153⟩
    have h155 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
    exact h155 h154
  have h157 : (NE A B) ∧ (NE c d) ∧ (¬(ME A B c d)) ∧ (SS c d A B) := ⟨h9, h7, h156, h139⟩
  have h158 : TP A B c d := ⟨h9, h7, h156, h139⟩
  have h159 : CO C D c := h2.2.2.2.2.2.1
  have h160 : CO C D d := h2.2.2.2.2.2.2.1
  have h161 : C = C := «cn:equalityreflexive» C
  have h162 : CO C D C := Or.inr (Or.inl h161)
  have h163 : CO c d C := «lemma:collinear5» C D c d C h10 h159 h160 h162
  have h177 : TP A B C D := by
    have hf : (¬(TP A B C D)) → False := by
      intro h164
      have h165 : NE D C := «lemma:inequalitysymmetric» C D h10
      have h172 : C = d := by
        have hf : (NE C d) → False := by
          intro h166
          have h167 : TP A B C d := «lemma:parallelcollinear» A B c d C h158 h163 h166
          have h168 : TP A B d C := («lemma:tarskiparallelflip» A B C d h167).2.1
          have h169 : CO d C D := («lemma:collinearorder» C D d h160).2.2.1
          have h170 : TP A B D C := «lemma:parallelcollinear» A B d C D h168 h169 h165
          have h171 : TP A B C D := («lemma:tarskiparallelflip» A B D C h170).2.1
          exact h164 h171
        exact Classical.byContradiction hf
      have h173 : TP A B c C := by subst h172; exact h158
      have h174 : CO c C D := («lemma:collinearorder» C D c h159).2.2.1
      have h175 : TP A B D C := «lemma:parallelcollinear» A B c C D h173 h174 h165
      have h176 : TP A B C D := («lemma:tarskiparallelflip» A B D C h175).2.1
      exact h164 h176
    exact Classical.byContradiction hf
  exact h177

end Euclid
