import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplementinequality
import EuclidLean.L_supplements
import EuclidLean.L_supplementsymmetric
import EuclidLean.Prop15
import EuclidLean.Prop31

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29» (A B C D G H E : 𝕄) (h1 : PR A B C D) (h2 : BE A G B) (h3 : BE C H D) (h4 : BE E G H) (h5 : OS A G H D) :
    (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := by
  have h6 : CO C H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h7 : NE G H := («lemma:betweennotequal» E G H h4).1
  have h8 : NE A B := («lemma:betweennotequal» A G B h2).2.2
  have h9 : NE C D := («lemma:betweennotequal» C H D h3).2.2
  obtain ⟨R, h10⟩ := id h5
  have h11 : OS D G H A := «lemma:oppositesidesymmetric» A G H D h5
  obtain ⟨v1_X, h12'⟩ := id h11
  have h12 : NC G H D := h12'.2.2
  have h13 : NC D H G := («lemma:NCorder» G H D h12).2.2.2.2
  have h14 : CO D H C := («lemma:collinearorder» C H D h6).2.2.2.2
  have h15 : H = H := «cn:equalityreflexive» H
  have h16 : CO D H H := Or.inr (Or.inr (Or.inl h15))
  have h17 : NE C H := («lemma:betweennotequal» C H D h3).2.1
  have h18 : NC C H G := «lemma:NChelper» D H G C H h13 h14 h16 h17
  have h19 : C = C := «cn:equalityreflexive» C
  have h20 : CO C H C := Or.inr (Or.inl h19)
  have h21 : CO C H D := h6
  have h22 : NE C D := («lemma:betweennotequal» C H D h3).2.2
  have h23 : NC C D G := «lemma:NChelper» C H G C D h18 h20 h21 h22
  obtain ⟨P, Q, S, h24⟩ := «proposition:31» C H D G h3 h23
  have h25 : BE P G Q := h24.1
  have h26 : EA P G H G H D := h24.2.2.2.2.1
  have h27 : EE G S S H := h24.2.2.2.2.2.2.2.2.2.2.1
  have h28 : EE P S S D := h24.2.2.2.2.2.2.2.2.2.2.2.1
  have h29 : EE C S S Q := h24.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h30 : BE C S Q := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h31 : BE G S H := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h32 : PR A B C D := h1
  obtain ⟨v2_U, v3_V, v4_u, v5_v, v6_X, h33'⟩ := id h32
  have h33 : ¬(ME A B C D) := h33'.2.2.2.2.2.2.2.2.1
  have h34 : P = P := «cn:equalityreflexive» P
  have h35 : NE P G := («lemma:betweennotequal» P G Q h25).2.1
  have h36 : NE G P := «lemma:inequalitysymmetric» P G h35
  have h37 : RA G P P := «lemma:ray4» G P P (Or.inr (Or.inl h34)) h36
  have h38 : BE P S D := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h39 : BE A R D := h10.1
  have h40 : CO G S H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
  have h41 : CO G H S := («lemma:collinearorder» G S H h40).2.2.2.1
  have h42 : CO G H R := h10.2.1
  have h43 : NC G H A := h10.2.2
  have h44 : EA G H D P G H := «lemma:equalanglessymmetric» P G H G H D h26
  have h45 : NC P G H := «lemma:equalanglesNC» G H D P G H h44
  have h46 : NC G H P := («lemma:NCorder» P G H h45).2.1
  have h47 : SS A P G H := ⟨D, R, S, h42, h41, h39, h38, h43, h46⟩
  have h48 : H = H := «cn:equalityreflexive» H
  have h49 : NE G H := («lemma:betweennotequal» E G H h4).1
  have h50 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h48)) h49
  have h51 : RA G P P := h37
  have h84 : ¬(AO H G A H G P) := by
    intro h52
    obtain ⟨M, h53⟩ := «lemma:crossbar2» H G A P H P h52 h47 h50 h51
    have h54 : RA G A M := h53.2
    have h55 : BE P S D := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h56 : BE G S H := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h57 : BE P M H := h53.1
    have h58 : EE G S H S := («lemma:congruenceflip» G S S H h27).2.2
    have h59 : EE S P S D := («lemma:congruenceflip» P S S D h28).2.1
    obtain ⟨K, h60⟩ := «postulate:Euclid5» P S D G H M h55 h56 h57 h58 h59 h12
    have h61 : BE G M K := h60.1
    have h62 : BE D H K := h60.2
    have h63 : CO G A M := «lemma:rayimpliescollinear» G A M h54
    have h64 : CO G M K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61))))
    have h65 : CO M G A := («lemma:collinearorder» G A M h63).2.2.1
    have h66 : CO M G K := («lemma:collinearorder» G M K h64).1
    have h67 : NE G M := «lemma:raystrict» G A M h54
    have h68 : NE M G := «lemma:inequalitysymmetric» G M h67
    have h69 : CO G A K := «lemma:collinear4» M G A K h65 h66 h68
    have h70 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    have h71 : CO A G K := («lemma:collinearorder» G A K h69).1
    have h72 : CO G A B := («lemma:collinearorder» A G B h70).1
    have h73 : CO G A K := («lemma:collinearorder» A G K h71).1
    have h74 : NE A G := («lemma:betweennotequal» A G B h2).2.1
    have h75 : NE G A := «lemma:inequalitysymmetric» A G h74
    have h76 : CO A B K := «lemma:collinear4» G A B K h72 h73 h75
    have h77 : CO H D K := Or.inr (Or.inr (Or.inr (Or.inl h62)))
    have h78 : CO H D C := («lemma:collinearorder» D H C h14).1
    have h79 : NE H D := («lemma:betweennotequal» C H D h3).1
    have h80 : CO D K C := «lemma:collinear4» H D K C h77 h78 h79
    have h81 : CO C D K := («lemma:collinearorder» D K C h80).2.2.1
    have h82 : (NE A B) ∧ (NE C D) ∧ (CO A B K) ∧ (CO C D K) := ⟨h8, h9, h76, h81⟩
    have h83 : ME A B C D := ⟨K, h8, h22, h76, h81⟩
    exact h33 h83
  have h183 : ¬(AO H G P H G A) := by
    intro h86
    have h87 : NC P G H := («lemma:NCorder» G H P h46).2.2.1
    have h88 : EA P G H H G P := «lemma:ABCequalsCBA» P G H h87
    have h89 : AO P G H H G A := «lemma:angleorderrespectscongruence2» H G P H G A P G H h86 h88
    have h93 : NC H G A := by
      have hf : (CO H G A) → False := by
        intro h90
        have h91 : CO G H A := («lemma:collinearorder» H G A h90).1
        have h92 : NC G H A := h10.2.2
        exact nc_co_false h92 h91
      exact nc_of_not_co hf
    have h94 : EA H G A A G H := «lemma:ABCequalsCBA» H G A h93
    have h95 : EA A G H H G A := «lemma:equalanglessymmetric» H G A A G H h94
    have h96 : AO P G H A G H := «lemma:angleorderrespectscongruence» P G H H G A A G H h89 h95
    have h97 : H = H := «cn:equalityreflexive» H
    have h98 : NE G H := h7
    have h99 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h97)) h98
    have h100 : BE P G Q := h24.1
    have h101 : SU P G H H Q := ⟨h99, h100⟩
    have h102 : BE D H C := «axiom:betweennesssymmetry» C H D h3
    have h103 : G = G := «cn:equalityreflexive» G
    have h104 : NE H G := «lemma:inequalitysymmetric» G H h98
    have h105 : RA H G G := «lemma:ray4» H G G (Or.inr (Or.inl h103)) h104
    have h106 : SU D H G G C := ⟨h105, h102⟩
    have h107 : EA P G H G H D := h24.2.2.2.2.1
    have h108 : EA G H D D H G := «lemma:ABCequalsCBA» G H D h12
    have h109 : EA P G H D H G := «lemma:equalanglestransitive» P G H G H D D H G h107 h108
    have h110 : EA H G Q G H C := «lemma:supplements» P G H D H G H Q G C h109 h101 h106
    have h111 : SU A G H H B := ⟨h99, h2⟩
    have h112 : AO H G B H G Q := «lemma:supplementinequality» A G H H B P G H H Q h111 h101 h96
    have h113 : BE B G A := «axiom:betweennesssymmetry» A G B h2
    have h114 : G = G := «cn:equalityreflexive» G
    have h115 : CO G H G := Or.inr (Or.inl h114)
    have h124 : NC G H B := by
      have hf : (CO G H B) → False := by
        intro h116
        have h117 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
        have h118 : CO B G A := («lemma:collinearorder» A G B h117).2.2.2.2
        have h119 : CO B G H := («lemma:collinearorder» G H B h116).2.2.1
        have h120 : NE G B := («lemma:betweennotequal» A G B h2).1
        have h121 : NE B G := «lemma:inequalitysymmetric» G B h120
        have h122 : CO G A H := «lemma:collinear4» B G A H h118 h119 h121
        have h123 : CO H G A := («lemma:collinearorder» G A H h122).2.2.1
        exact nc_co_false h93 h123
      exact nc_of_not_co hf
    have h125 : OS B G H A := ⟨G, h113, h115, h124⟩
    have h126 : OS A G H B := «lemma:oppositesidesymmetric» B G H A h125
    have h127 : SS A P G H := ⟨D, R, S, h42, h41, h39, h38, h43, h46⟩
    have h128 : SS P A G H := («lemma:samesidesymmetric» A P G H h127).1
    have h129 : OS P G H B := «lemma:planeseparation» P A G H B h128 h126
    obtain ⟨L, h130⟩ := id h129
    have h131 : BE P L B := h130.1
    have h132 : BE B L P := «axiom:betweennesssymmetry» P L B h131
    have h133 : CO G H L := h130.2.1
    have h134 : EA G H C H G Q := «lemma:equalanglessymmetric» H G Q G H C h110
    have h135 : NC H G Q := «lemma:equalanglesNC» G H C H G Q h134
    have h138 : NC G H Q := by
      have hf : (CO G H Q) → False := by
        intro h136
        have h137 : CO H G Q := («lemma:collinearorder» G H Q h136).1
        exact nc_co_false h135 h137
      exact nc_of_not_co hf
    have h139 : NC G H B := h124
    have h140 : BE Q G P := «axiom:betweennesssymmetry» P G Q h100
    have h141 : SS B Q G H := ⟨P, L, G, h133, h115, h132, h140, h139, h138⟩
    have h142 : AO H G B H G Q := h112
    have h143 : SS B Q G H := h141
    have h144 : RA G H H := h50
    have h145 : Q = Q := «cn:equalityreflexive» Q
    have h146 : NE Q G := («lemma:betweennotequal» Q G P h140).2.1
    have h147 : NE G Q := «lemma:inequalitysymmetric» Q G h146
    have h148 : RA G Q Q := «lemma:ray4» G Q Q (Or.inr (Or.inl h145)) h147
    obtain ⟨M, h149⟩ := «lemma:crossbar2» H G B Q H Q h142 h143 h144 h148
    have h150 : RA G B M := h149.2
    have h151 : EE G S H S := («lemma:congruenceflip» G S S H h27).2.2
    have h152 : BE Q S C := «axiom:betweennesssymmetry» C S Q h30
    have h153 : BE G S H := h24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h154 : BE Q M H := h149.1
    have h155 : EE S Q C S := «lemma:congruencesymmetric» C S S Q h29
    have h156 : EE S Q S C := («lemma:congruenceflip» S Q C S h155).2.2
    have h157 : NC G H C := («lemma:NCorder» C H G h18).2.2.2.2
    obtain ⟨K, h158⟩ := «postulate:Euclid5» Q S C G H M h152 h153 h154 h151 h156 h157
    have h159 : BE G M K := h158.1
    have h160 : BE C H K := h158.2
    have h161 : CO G B M := «lemma:rayimpliescollinear» G B M h150
    have h162 : CO G M K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h159))))
    have h163 : CO M G B := («lemma:collinearorder» G B M h161).2.2.1
    have h164 : CO M G K := («lemma:collinearorder» G M K h162).1
    have h165 : NE G M := «lemma:raystrict» G B M h150
    have h166 : NE M G := «lemma:inequalitysymmetric» G M h165
    have h167 : CO G B K := «lemma:collinear4» M G B K h163 h164 h166
    have h168 : CO B G A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h113))))
    have h169 : CO B G K := («lemma:collinearorder» G B K h167).1
    have h170 : CO G B A := («lemma:collinearorder» B G A h168).1
    have h171 : CO G B K := («lemma:collinearorder» B G K h169).1
    have h172 : NE B G := («lemma:betweennotequal» B G A h113).2.1
    have h173 : NE G B := «lemma:inequalitysymmetric» B G h172
    have h174 : CO B A K := «lemma:collinear4» G B A K h170 h171 h173
    have h175 : CO A B K := («lemma:collinearorder» B A K h174).1
    have h176 : CO H C K := Or.inr (Or.inr (Or.inr (Or.inl h160)))
    have h177 : CO H C D := («lemma:collinearorder» C H D h21).1
    have h178 : NE H C := («lemma:betweennotequal» D H C h102).1
    have h179 : CO C K D := «lemma:collinear4» H C K D h176 h177 h178
    have h180 : CO C D K := («lemma:collinearorder» C K D h179).2.2.2.1
    have h181 : (CO A B K) ∧ (CO C D K) := ⟨h175, h180⟩
    have h182 : ME A B C D := ⟨K, h8, h22, h175, h180⟩
    exact h33 h182
  have h186 : NC H G P := by
    have hf : (CO H G P) → False := by
      intro h184
      have h185 : CO G H P := («lemma:collinearorder» H G P h184).1
      exact nc_co_false h46 h185
    exact nc_of_not_co hf
  have h190 : NC H G A := by
    have hf : (CO H G A) → False := by
      intro h187
      have h188 : CO G H A := («lemma:collinearorder» H G A h187).1
      obtain ⟨v7_X, h189'⟩ := id h5
      have h189 : NC G H A := h189'.2.2
      exact nc_co_false h189 h188
    exact nc_of_not_co hf
  have h194 : EA H G A H G P := by
    have hf : (¬(EA H G A H G P)) → False := by
      intro h191
      have h192 : AO H G A H G P := «lemma:angletrichotomy2» H G A H G P h190 h186 h191 h183
      have h193 : ¬(AO H G A H G P) := h84
      exact h193 h192
    exact Classical.byContradiction hf
  have h195 : EA H G P P G H := «lemma:ABCequalsCBA» H G P h186
  have h196 : EA P G H G H D := h24.2.2.2.2.1
  have h197 : EA H G P G H D := «lemma:equalanglestransitive» H G P P G H G H D h195 h196
  have h198 : EA G H D D H G := «lemma:ABCequalsCBA» G H D h12
  have h199 : EA H G P D H G := «lemma:equalanglestransitive» H G P G H D D H G h197 h198
  have h200 : EA H G A D H G := «lemma:equalanglestransitive» H G A H G P D H G h194 h199
  have h204 : NC A G H := by
    have hf : (CO A G H) → False := by
      intro h201
      have h202 : CO G H A := («lemma:collinearorder» A G H h201).2.1
      have h203 : NC G H A := h10.2.2
      exact nc_co_false h203 h202
    exact nc_of_not_co hf
  have h205 : EA A G H H G A := «lemma:ABCequalsCBA» A G H h204
  have h206 : EA A G H D H G := «lemma:equalanglestransitive» A G H H G A D H G h205 h200
  have h207 : NC D H G := «lemma:equalanglesNC» A G H D H G h206
  have h208 : EA D H G G H D := «lemma:ABCequalsCBA» D H G h207
  have h209 : EA A G H G H D := «lemma:equalanglestransitive» A G H D H G G H D h206 h208
  have h210 : BE A G B := h2
  have h211 : BE E G H := h4
  have h212 : BE H G E := «axiom:betweennesssymmetry» E G H h211
  have h213 : NC A G H := h204
  have h214 : EA A G H E G B := («proposition:15» A G B H E h210 h212 h213).1
  have h215 : EA E G B A G H := «lemma:equalanglessymmetric» A G H E G B h214
  have h216 : EA E G B G H D := «lemma:equalanglestransitive» E G B A G H G H D h215 h209
  have h217 : EA A G H G H D := h209
  have h218 : H = H := «cn:equalityreflexive» H
  have h219 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h218)) h49
  have h220 : SU A G H H B := ⟨h219, h210⟩
  have h229 : NC B G H := by
    have hf : (CO B G H) → False := by
      intro h221
      have h222 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h210))))
      have h223 : CO B G A := («lemma:collinearorder» A G B h222).2.2.2.2
      have h224 : NE G B := («lemma:betweennotequal» A G B h210).1
      have h225 : NE B G := «lemma:inequalitysymmetric» G B h224
      have h226 : CO G H A := «lemma:collinear4» B G H A h221 h223 h225
      have h227 : CO A G H := («lemma:collinearorder» G H A h226).2.2.1
      have h228 : NC A G H := h204
      exact nc_co_false h228 h227
    exact nc_of_not_co hf
  have h230 : EA B G H B G H := «lemma:equalanglesreflexive» B G H h229
  have h231 : EA G H D A G H := «lemma:equalanglessymmetric» A G H G H D h217
  have h232 : EA A G H H G A := «lemma:ABCequalsCBA» A G H h213
  have h233 : EA G H D H G A := «lemma:equalanglestransitive» G H D A G H H G A h231 h232
  have h234 : SU B G H H A := «lemma:supplementsymmetric» A G H H B h220
  have h235 : RT B G H G H D := ⟨B, G, A, H, H, h234, h230, h233⟩
  have h236 : (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := ⟨h209, h216, h235⟩
  exact h236

end Euclid
