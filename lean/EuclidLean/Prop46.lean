import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_8_2
import EuclidLean.L_9_5
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_PGsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray2
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_samenotopposite
import EuclidLean.L_triangletoparallelogram
import EuclidLean.Prop11B
import EuclidLean.Prop31short
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:46» (A B R : 𝕄) (h1 : NE A B) (h2 : NC A B R) :
    ∃ X Y, (SQ A B X Y) ∧ (OS Y A B R) ∧ (PG A B X Y) := by
  have h3 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨F, h4⟩ := «lemma:extension» B A A B h3 h1
  have h5 : BE B A F := h4.1
  have h6 : NC B A R := («lemma:NCorder» A B R h2).1
  have h7 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h8 : B = B := «cn:equalityreflexive» B
  have h9 : CO B A B := Or.inr (Or.inl h8)
  have h10 : NE B F := («lemma:betweennotequal» B A F h5).2.2
  have h11 : NC B F R := «lemma:NChelper» B A R B F h6 h9 h7 h10
  obtain ⟨C, h12⟩ := «proposition:11B» B A F R h5 h11
  have h13 : OS C B F R := h12.2
  obtain ⟨v1_X, h14'⟩ := id h13
  have h14 : NC B F C := h14'.2.2
  have h15 : CO B F A := («lemma:collinearorder» B A F h7).2.2.2.1
  have h16 : CO B F B := Or.inr (Or.inl h8)
  have h17 : NC B A C := «lemma:NChelper» B F C B A h14 h16 h15 h3
  have h18 : NE A C := («lemma:NCdistinct» B A C h17).2.1
  obtain ⟨D, h19⟩ := «lemma:layoff» A C A B h18 h1
  have h20 : RA A C D := h19.1
  have h21 : RA A D C := «lemma:ray5» A C D h20
  have h22 : A = A := «cn:equalityreflexive» A
  have h23 : CO A B A := Or.inr (Or.inl h22)
  obtain ⟨q, h24⟩ := id h13
  have h25 : BE C q R := h24.1
  have h26 : CO B F q := h24.2.1
  have h27 : NC B F C := h14
  have h28 : CO B F A := h15
  have h29 : CO F B q := («lemma:collinearorder» B F q h26).1
  have h30 : B = B := «cn:equalityreflexive» B
  have h31 : NC A B C := «lemma:NChelper» B F C A B h27 h28 h16 h1
  have h32 : CO A B F := («lemma:collinearorder» B A F h7).1
  have h33 : CO F B A := («lemma:collinearorder» B F A h28).1
  have h34 : NE B F := («lemma:betweennotequal» B A F h5).2.2
  have h35 : NE F B := «lemma:inequalitysymmetric» B F h34
  have h36 : CO B A q := «lemma:collinear4» F B A q h33 h29 h35
  have h37 : CO A B q := («lemma:collinearorder» B A q h36).1
  have h38 : OS C A B R := ⟨q, h25, h37, h31⟩
  have h39 : OS D A B R := «lemma:9.5» C A B R A D h38 h21 h23
  have h40 : NC C A B := («lemma:NCorder» A B C h31).2.2.1
  have h41 : A = A := «cn:equalityreflexive» A
  have h42 : CO C A A := Or.inr (Or.inr (Or.inl h41))
  have h43 : CO A C D := «lemma:rayimpliescollinear» A C D h20
  have h44 : CO C A D := («lemma:collinearorder» A C D h43).1
  have h45 : NE A D := «lemma:ray2» A D C h21
  have h46 : NC C A B := («lemma:NCorder» A B C h31).2.2.1
  have h47 : (NC C A B) ∧ (CO C A A) ∧ (CO C A D) ∧ (NE A D) := ⟨h40, h42, h44, h45⟩
  have h48 : NC A D B := «lemma:NChelper» C A B A D h46 h42 h44 h45
  have h49 : NC A B D := («lemma:NCorder» A D B h48).2.2.2.1
  have h50 : BE F A B := «axiom:betweennesssymmetry» B A F h5
  have h51 : CO A B F := h32
  have h52 : CO A B B := Or.inr (Or.inr (Or.inl h30))
  have h53 : NE A B := h1
  have h54 : NC F B D := «lemma:NChelper» A B D F B h49 h51 h52 h35
  obtain ⟨G, e, M, h55⟩ := «proposition:31short» F A B D h50 h54
  have h56 : BE G D e := h55.1
  have h57 : PR G e F B := h55.2.2.1
  have h58 : BE G M B := h55.2.2.2.1
  have h59 : BE D M A := h55.2.2.2.2
  have h60 : PR G e A B := «lemma:collinearparallel» G e F B A h57 h33 h53
  have h61 : PR A B G e := «lemma:parallelsymmetric» G e A B h60
  have h62 : CO G D e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h56))))
  have h63 : CO G e D := («lemma:collinearorder» G D e h62).2.2.2.1
  obtain ⟨E, h64⟩ := «lemma:triangletoparallelogram» A B G e D h61 h63
  have h65 : CO G e E := h64.2
  have h66 : RR B A C := h12.1
  have h67 : RR C A B := «lemma:8.2» B A C h66
  have h68 : CO C A D := h44
  have h69 : NE D A := «lemma:inequalitysymmetric» A D h45
  have h70 : RR D A B := «lemma:collinearright» C A B D h67 h68 h69
  have h71 : RR B A D := «lemma:8.2» D A B h70
  have h72 : EA G D A D A B := h55.2.1
  have h73 : RR G D A := «lemma:equaltorightisright» D A B G D A h70 h72
  obtain ⟨p, h74⟩ := id h73
  have h75 : BE G D p := h74.1
  have h76 : EE G D p D := h74.2.1
  have h77 : EE G A p A := h74.2.2.1
  have h78 : NE D A := h69
  have h79 : BE p D G := «axiom:betweennesssymmetry» G D p h75
  have h80 : EE p D G D := «lemma:congruencesymmetric» G D p D h76
  have h81 : EE p A G A := «lemma:congruencesymmetric» G A p A h77
  have h82 : RR p D A := ⟨G, h79, h80, h81, h78⟩
  have h83 : PG D E B A := h64.1
  have h84 : PR D A E B := h83.2
  have h85 : TP D A E B := «lemma:paralleldef2B» D A E B h84
  have h86 : SS E B D A := h85.2.2.2
  have h87 : D = D := «cn:equalityreflexive» D
  have h88 : CO D A D := Or.inr (Or.inl h87)
  have h89 : NC D A B := («lemma:NCorder» A D B h48).1
  have h90 : BE B M G := «axiom:betweennesssymmetry» G M B h58
  have h91 : CO D M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h59))))
  have h92 : CO D A M := («lemma:collinearorder» D M A h91).2.2.2.1
  have h93 : OS B D A G := ⟨M, h90, h92, h89⟩
  have h94 : OS E D A G := «lemma:planeseparation» E B D A G h86 h93
  obtain ⟨v2_X, h95'⟩ := id h94
  have h95 : NC D A E := h95'.2.2
  have h96 : OS G D A E := «lemma:oppositesidesymmetric» E D A G h94
  obtain ⟨v3_X, h97'⟩ := id h96
  have h97 : NC D A G := h97'.2.2
  obtain ⟨d, h98⟩ := id h94
  have h99 : BE E d G := h98.1
  have h100 : CO D A d := h98.2.1
  have h101 : NC D A E := h95
  have h102 : NE E G := («lemma:betweennotequal» E d G h99).2.2
  have h103 : NE G E := «lemma:inequalitysymmetric» E G h102
  have h104 : NE G D := («lemma:NCdistinct» D A G h97).2.2.2.2.2
  have h105 : NE D E := («lemma:NCdistinct» D A E h101).2.2.1
  have h108 : ¬(SS E G D A) := by
    intro h106
    have h107 : ¬(OS E D A G) := «lemma:samenotopposite» E G D A h106
    exact h107 h94
  have h115 : ¬(BE D G E) := by
    intro h109
    have h110 : CO D A D := h88
    have h111 : BE G D e := h55.1
    have h112 : BE E G D := «axiom:betweennesssymmetry» D G E h109
    have h113 : BE E D e := «lemma:3.7a» E G D e h112 h111
    have h114 : SS E G D A := ⟨e, D, D, h110, h110, h113, h111, h101, h97⟩
    exact h108 h114
  have h120 : ¬(BE G E D) := by
    intro h116
    have h117 : BE G D e := h55.1
    have h118 : BE E D e := «lemma:3.6a» G E D e h116 h117
    have h119 : SS E G D A := ⟨e, D, D, h88, h88, h118, h117, h101, h97⟩
    exact h108 h119
  have h121 : CO e G D := («lemma:collinearorder» G e D h63).1
  have h122 : CO e G E := («lemma:collinearorder» G e E h65).1
  have h123 : NC G e F := («lemma:parallelNC» G e F B h57).1
  have h124 : NE G e := («lemma:NCdistinct» G e F h123).1
  have h125 : NE e G := «lemma:inequalitysymmetric» G e h124
  have h126 : CO G D E := «lemma:collinear4» e G D E h121 h122 h125
  have h127 : (G = D) ∨ (G = E) ∨ (D = E) ∨ (BE D G E) ∨ (BE G D E) ∨ (BE G E D) := h126
  have h156 : BE G D E := by
    rcases h127 with h129 | h134 | h139 | h144 | h149 | h151
    · have h132 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h130
          have h131 : NE G D := h104
          exact h131 h129
        exact Classical.byContradiction hf
      exact h132
    · have h137 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h135
          have h136 : NE G E := h103
          exact h136 h134
        exact Classical.byContradiction hf
      exact h137
    · have h142 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h140
          have h141 : NE D E := h105
          exact h141 h139
        exact Classical.byContradiction hf
      exact h142
    · have h147 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h145
          have h146 : ¬(BE D G E) := h115
          exact h146 h144
        exact Classical.byContradiction hf
      exact h147
    · exact h149
    · have h154 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h152
          have h153 : ¬(BE G E D) := h120
          exact h153 h151
        exact Classical.byContradiction hf
      exact h154
  have h157 : CO G D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h156))))
  have h158 : NE E D := «lemma:inequalitysymmetric» D E h105
  have h159 : RR E D A := «lemma:collinearright» G D A E h73 h157 h158
  have h160 : PG D E B A := h64.1
  have h161 : (EE D A E B) ∧ (EE D E A B) ∧ (EA E D A A B E) ∧ (EA D A B B E D) ∧ (TC E D A A B E) := «proposition:34» D E B A h160
  have h162 : EE D A E B := h161.1
  have h163 : EE D E A B := h161.2.1
  have h164 : EA E D A A B E := h161.2.2.1
  have h165 : EA D A B B E D := h161.2.2.2.1
  have h166 : EE A B D E := «lemma:congruencesymmetric» D E A B h163
  have h167 : EE A B E D := («lemma:congruenceflip» A B D E h166).2.2
  have h168 : EE A D A B := h19.2
  have h169 : EE A B A D := «lemma:congruencesymmetric» A D A B h168
  have h170 : EE A D E B := («lemma:congruenceflip» D A E B h162).2.1
  have h171 : EE A B E B := «lemma:congruencetransitive» A B A D E B h169 h170
  have h172 : EE A B B E := («lemma:congruenceflip» A B E B h171).2.2
  have h173 : EE A B D A := («lemma:congruenceflip» A B A D h169).2.2
  have h174 : RR D A B := h70
  have h175 : RR E D A := h159
  have h176 : EA B E D D A B := «lemma:equalanglessymmetric» D A B B E D h165
  have h177 : EA A B E E D A := «lemma:equalanglessymmetric» E D A A B E h164
  have h178 : RR B E D := «lemma:equaltorightisright» D A B B E D h174 h176
  have h179 : RR A B E := «lemma:equaltorightisright» E D A A B E h175 h177
  have h180 : (EE A B E D) ∧ (EE A B B E) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B E) ∧ (RR B E D) ∧ (RR E D A) := ⟨h167, h172, h173, h70, h179, h178, h159⟩
  have h181 : SQ A B E D := ⟨h167, h172, h173, h174, h179, h178, h175⟩
  have h182 : PG B A D E := «lemma:PGsymmetric» D E B A h160
  have h183 : PG A B E D := «lemma:PGflip» B A D E h182
  have h184 : (SQ A B E D) ∧ (OS D A B R) ∧ (PG A B E D) := ⟨h181, h39, h183⟩
  exact ⟨E, D, h184⟩

end Euclid
