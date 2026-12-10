import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_III_20D
import EuclidLean.L_III_31A
import EuclidLean.L_IV_12A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumassociative
import EuclidLean.L_anglesumassociative2
import EuclidLean.L_anglesumassociative3
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_footbetween
import EuclidLean.L_halfangleisacute
import EuclidLean.L_hypotenuseleg
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessanglesum
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_rightreverse
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_supplementinequality
import EuclidLean.L_supplements
import EuclidLean.Prop01
import EuclidLean.Prop04
import EuclidLean.Prop05
import EuclidLean.Prop08
import EuclidLean.Prop09
import EuclidLean.Prop12
import EuclidLean.Prop19
import EuclidLean.Prop23C
import EuclidLean.Prop25
import EuclidLean.Prop32
import EuclidLean.PropIV_11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.16A» (J K P Q A : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) :
    ∃ B F G H C L E X Y, (ON B J) ∧ (ON F J) ∧ (ON G J) ∧ (ON H J) ∧ (EE A B B F) ∧ (EE B F F G) ∧ (EE F G G H) ∧ (EE G H H A) ∧ (EA H A B A B F) ∧ (EA A B F B F G) ∧ (EA B F G F G H) ∧ (EA F G H G H A) ∧ (CR A F B G) ∧ (ON C J) ∧ (ON L J) ∧ (EE A C C L) ∧ (EE C L L A) ∧ (ON E J) ∧ (ON X J) ∧ (ON Y J) ∧ (EE A X X Y) ∧ (EE X Y Y B) ∧ (EE Y B B E) ∧ (EE B E E C) := by
  obtain ⟨B, F, G, H, h3⟩ := «proposition:IV.11» J K P Q A h1 h2
  have h4 : ON B J := h3.1
  have h5 : ON F J := h3.2.1
  have h6 : ON G J := h3.2.2.1
  have h7 : ON H J := h3.2.2.2.1
  have h8 : EE A B B F := h3.2.2.2.2.1
  have h9 : EE B F F G := h3.2.2.2.2.2.1
  have h10 : EE F G G H := h3.2.2.2.2.2.2.1
  have h11 : EE G H H A := h3.2.2.2.2.2.2.2.1
  have h12 : EA H A B A B F := h3.2.2.2.2.2.2.2.2.1
  have h13 : EA A B F B F G := h3.2.2.2.2.2.2.2.2.2.1
  have h14 : EA B F G F G H := h3.2.2.2.2.2.2.2.2.2.2.1
  have h15 : EA F G H G H A := h3.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : CR A F B G := h3.2.2.2.2.2.2.2.2.2.2.2.2
  have h17 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h18 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h4
  have h19 : EE K F P Q := «axiom:circle-center-radius» J K P Q F h1 h5
  have h20 : EE K G P Q := «axiom:circle-center-radius» J K P Q G h1 h6
  have h21 : EE K H P Q := «axiom:circle-center-radius» J K P Q H h1 h7
  have h22 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h23 : NE K B := «lemma:centernotoncircle» J K P Q B h1 h4
  have h24 : NE K F := «lemma:centernotoncircle» J K P Q F h1 h5
  have h25 : NE K G := «lemma:centernotoncircle» J K P Q G h1 h6
  have h26 : NE P Q := «axiom:nocollapse» K G P Q h25 h20
  have h27 : NE A K := «lemma:inequalitysymmetric» K A h22
  have h28 : NE F K := «lemma:inequalitysymmetric» K F h24
  obtain ⟨D, h29⟩ := «lemma:extension» A K P Q h27 h26
  have h30 : BE A K D := h29.1
  have h31 : EE K D P Q := h29.2
  have h32 : ON D J := ⟨P, Q, K, h1, h31, h26⟩
  have h33 : EE P Q K A := «lemma:congruencesymmetric» K A P Q h17
  have h34 : EE P Q K B := «lemma:congruencesymmetric» K B P Q h18
  have h35 : EE P Q K F := «lemma:congruencesymmetric» K F P Q h19
  have h36 : EE P Q K G := «lemma:congruencesymmetric» K G P Q h20
  have h37 : EE P Q K H := «lemma:congruencesymmetric» K H P Q h21
  have h38 : EE P Q K D := «lemma:congruencesymmetric» K D P Q h31
  have h39 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h17 h34
  have h40 : EE K A K F := «lemma:congruencetransitive» K A P Q K F h17 h35
  have h41 : EE K A K G := «lemma:congruencetransitive» K A P Q K G h17 h36
  have h42 : EE K A K D := «lemma:congruencetransitive» K A P Q K D h17 h38
  have h43 : EE K B K F := «lemma:congruencetransitive» K B P Q K F h18 h35
  have h44 : EE K B K D := «lemma:congruencetransitive» K B P Q K D h18 h38
  have h45 : EE K F K A := «lemma:congruencetransitive» K F P Q K A h19 h33
  have h46 : EE K F K G := «lemma:congruencetransitive» K F K A K G h45 h41
  have h47 : EE K F K H := «lemma:congruencetransitive» K F P Q K H h19 h37
  have h48 : EE K F K D := «lemma:congruencetransitive» K F K A K D h45 h42
  have h49 : EE K G K D := «lemma:congruencetransitive» K G P Q K D h20 h38
  have h50 : NE H A := («lemma:angledistinct» H A B A B F h12).1
  have h51 : NE A B := («lemma:angledistinct» A B F B F G h13).1
  have h52 : NE B F := («lemma:angledistinct» B F G F G H h14).1
  have h53 : NE A F := («lemma:angledistinct» A B F B F G h13).2.2.1
  have h54 : NE F G := («lemma:angledistinct» F G H G H A h15).1
  have h55 : NE G H := («lemma:angledistinct» F G H G H A h15).2.1
  have h56 : NE F H := («lemma:angledistinct» F G H G H A h15).2.2.1
  have h57 : NE G A := («lemma:angledistinct» F G H G H A h15).2.2.2.2.2
  have h58 : NE A G := «lemma:inequalitysymmetric» G A h57
  have h59 : NE F A := «lemma:inequalitysymmetric» A F h53
  have h60 : NE B K := «lemma:inequalitysymmetric» K B h23
  have h61 : NE B G := («lemma:angledistinct» B F G F G H h14).2.2.1
  have h62 : EE K B K G := «lemma:congruencetransitive» K B K F K G h43 h46
  have h63 : EE A B F G := «lemma:congruencetransitive» A B B F F G h8 h9
  have h64 : EE A B G H := «lemma:congruencetransitive» A B F G G H h63 h10
  have h65 : EE A B H A := «lemma:congruencetransitive» A B G H H A h64 h11
  have h66 : EE B A H A := («lemma:congruenceflip» A B H A h65).2.1
  have h67 : EE B F G H := «lemma:congruencetransitive» B F F G G H h9 h10
  have h68 : EE B F H G := («lemma:congruenceflip» B F G H h67).2.2
  have h69 : EA A B F F G H := «lemma:equalanglestransitive» A B F B F G F G H h13 h14
  have h70 : EA A B F G H A := «lemma:equalanglestransitive» A B F F G H G H A h69 h15
  have h71 : NC G H A := «lemma:equalanglesNC» A B F G H A h70
  have h72 : EA G H A A H G := «lemma:ABCequalsCBA» G H A h71
  have h73 : EA A B F A H G := «lemma:equalanglestransitive» A B F G H A A H G h70 h72
  have h74 : EE A F A G := («proposition:04» B A H A F G h66 h68 h73).1
  have h75 : NC F A G := «lemma:circleNC» K F A G h45 h46 h28 h59 h54 h58
  have h76 : OS F K A G := («lemma:IV.12A» J K P Q F A G h1 h5 h2 h6 h74 h75).1
  have h77 : NC F K A := («lemma:IV.12A» J K P Q F A G h1 h5 h2 h6 h74 h75).2
  have h78 : EE G F G H := («lemma:congruenceflip» F G G H h10).2.1
  have h79 : NC F G H := «lemma:circleNC» K F G H h46 h47 h28 h54 h56 h55
  have h80 : OS F K G H := («lemma:IV.12A» J K P Q F G H h1 h5 h6 h7 h78 h79).1
  have h81 : NC F K G := («lemma:IV.12A» J K P Q F G H h1 h5 h6 h7 h78 h79).2
  have h82 : EE B A B F := («lemma:congruenceflip» A B B F h8).2.1
  have h83 : NC A B F := «lemma:circleNC» K A B F h39 h40 h27 h51 h53 h52
  have h84 : OS A K B F := («lemma:IV.12A» J K P Q A B F h1 h2 h4 h5 h82 h83).1
  have h85 : NC A K B := («lemma:IV.12A» J K P Q A B F h1 h2 h4 h5 h82 h83).2
  have h86 : EE F B F G := («lemma:congruenceflip» B F F G h9).2.1
  have h87 : NC B F G := «lemma:circleNC» K B F G h43 h62 h60 h52 h61 h54
  have h88 : OS B K F G := («lemma:IV.12A» J K P Q B F G h1 h4 h5 h6 h86 h87).1
  have h89 : NC B K F := («lemma:IV.12A» J K P Q B F G h1 h4 h5 h6 h86 h87).2
  obtain ⟨Z, h90⟩ := id h16
  have h91 : BE A Z F := h90.1
  have h92 : BE B Z G := h90.2
  have h93 : NC K A F := («lemma:NCorder» F K A h77).2.1
  have h94 : SS F F K A := «lemma:samesidereflexive» K A F h93
  have h95 : (BE A Z F) ∨ (Z = F) ∨ (BE A F Z) := Or.inl h91
  have h96 : RA A F Z := «lemma:ray4» A Z F (Or.inl h91) h53
  have h97 : A = A := «cn:equalityreflexive» A
  have h98 : CO K A A := Or.inr (Or.inr (Or.inl h97))
  have h99 : SS F Z K A := «lemma:sameside2» F F K A A Z h94 h98 h96
  have h100 : SS Z F K A := («lemma:samesidesymmetric» F Z K A h99).1
  have h101 : OS Z K A G := «lemma:planeseparation» Z F K A G h100 h76
  obtain ⟨T, h102⟩ := id h101
  have h103 : BE Z T G := h102.1
  have h104 : CO K A T := h102.2.1
  have h105 : NC K A Z := h102.2.2
  have h106 : BE G T Z := «axiom:betweennesssymmetry» Z T G h103
  have h107 : BE G Z B := «axiom:betweennesssymmetry» B Z G h92
  have h108 : BE T Z B := «lemma:3.6a» G T Z B h106 h107
  have h109 : NE T Z := («lemma:betweennotequal» G T Z h106).1
  have h110 : (BE T B Z) ∨ (B = Z) ∨ (BE T Z B) := Or.inr (Or.inr (h108))
  have h111 : RA T Z B := «lemma:ray4» T B Z (Or.inr (Or.inr (h108))) h109
  have h112 : SS Z Z K A := «lemma:samesidereflexive» K A Z h105
  have h113 : CO K T A := («lemma:collinearorder» K A T h104).2.2.2.1
  have h114 : SS Z B K A := «lemma:sameside2» Z Z K A T B h112 h113 h111
  have h115 : SS B Z K A := («lemma:samesidesymmetric» Z B K A h114).1
  have h116 : SS B F K A := «lemma:samesidetransitive» B Z K A F h115 h100
  obtain ⟨W, h117⟩ := id h84
  have h118 : BE A W F := h117.1
  have h119 : CO K B W := h117.2.1
  have h120 : NC K B A := h117.2.2
  have h121 : K = K := «cn:equalityreflexive» K
  have h128 : ¬(K = W) := by
    intro h122
    have h123 : W = K := «lemma:equalitysymmetric» K W h122
    have h124 : BE A K F := by subst h122; exact h118
    have h125 : CO A K F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h124))))
    have h126 : CO K A F := («lemma:collinearorder» A K F h125).1
    have h127 : NC K A F := h93
    exact nc_co_false h127 h126
  have h129 : NE K W := h128
  have h130 : (BE A W F) ∨ (W = F) ∨ (BE A F W) := Or.inl h118
  have h131 : RA A F W := «lemma:ray4» A W F (Or.inl h118) h53
  have h132 : SS F W K A := «lemma:sameside2» F F K A A W h94 h98 h131
  have h133 : SS B W K A := «lemma:samesidetransitive» B F K A W h116 h132
  have h139 : ¬(BE B K W) := by
    intro h134
    have h135 : CO K A K := Or.inr (Or.inl h121)
    have h136 : NC K A B := («lemma:NCorder» A K B h85).1
    have h137 : OS B K A W := ⟨K, h134, h135, h136⟩
    have h138 : ¬(OS B K A W) := «lemma:samenotopposite» B W K A h133
    exact h138 h137
  have h140 : (K = B) ∨ (K = W) ∨ (B = W) ∨ (BE B K W) ∨ (BE K B W) ∨ (BE K W B) := h119
  have h141 : (B = W) ∨ (BE K B W) ∨ (BE K W B) := Or.elim h140 (fun h => False.elim (h23 h)) (fun h => Or.elim h (fun h => False.elim (h129 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h139 h)) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h156 : RA K B W := by
    rcases h141 with h143 | h148 | h152
    · have h144 : W = B := «lemma:equalitysymmetric» B W h143
      have h145 : (BE K W B) ∨ (W = B) ∨ (BE K B W) := Or.inr (Or.inl h144)
      have h146 : RA K B W := «lemma:ray4» K W B (Or.inr (Or.inl h144)) h23
      exact h146
    · have h149 : (BE K W B) ∨ (W = B) ∨ (BE K B W) := Or.inr (Or.inr (h148))
      have h150 : RA K B W := «lemma:ray4» K W B (Or.inr (Or.inr (h148))) h23
      exact h150
    · have h153 : (BE K W B) ∨ (W = B) ∨ (BE K B W) := Or.inl h152
      have h154 : RA K B W := «lemma:ray4» K W B (Or.inl h152) h23
      exact h154
  have h157 : NE K A := h22
  have h158 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := Or.inr (Or.inl h97)
  have h159 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h97)) h157
  have h160 : F = F := «cn:equalityreflexive» F
  have h161 : (BE K F F) ∨ (F = F) ∨ (BE K F F) := Or.inr (Or.inl h160)
  have h162 : RA K F F := «lemma:ray4» K F F (Or.inr (Or.inl h160)) h24
  have h163 : B = B := «cn:equalityreflexive» B
  have h164 : (BE K B B) ∨ (B = B) ∨ (BE K B B) := Or.inr (Or.inl h163)
  have h165 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl h163)) h23
  have h166 : EA A K B A K B := «lemma:equalanglesreflexive» A K B h85
  have h167 : EA A K B A K W := «lemma:equalangleshelper» A K B A K B A W h166 h159 h156
  have h168 : NC B K F := h89
  have h169 : EA B K F B K F := «lemma:equalanglesreflexive» B K F h168
  have h170 : EA B K F W K F := «lemma:equalangleshelper» B K F B K F W F h169 h156 h162
  have h171 : AS A K B B K F A K F := ⟨W, h167, h170, h118⟩
  have h172 : NC K A B := («lemma:NCorder» A K B h85).1
  have h173 : NC K B F := («lemma:NCorder» B K F h168).1
  have h174 : TR K A B := h172
  have h175 : TR K B F := h173
  have h176 : EE K B K A := «lemma:congruencesymmetric» K A K B h39
  have h177 : EE A B B F := h3.2.2.2.2.1
  have h178 : EA A K B B K F := («proposition:08» K A B K B F h174 h175 h39 h43 h177).1
  have h179 : DA A K F A K B := «lemma:sumofequalsisdouble» A K B B K F A K F h178 h171
  obtain ⟨M, h180⟩ := id h76
  have h181 : BE F M G := h180.1
  have h182 : CO K A M := h180.2.1
  have h183 : OS G K A F := «lemma:oppositesidesymmetric» F K A G h76
  obtain ⟨V, h184⟩ := id h183
  have h185 : NC K A G := h184.2.2
  have h186 : NC K F G := («lemma:NCorder» F K G h81).1
  have h187 : TR K F G := h186
  have h188 : EE K G K B := «lemma:congruencesymmetric» K B K G h62
  have h189 : EE F G A B := «lemma:congruencesymmetric» A B F G h63
  have h190 : EA F K G A K B := («proposition:08» K F G K A B h187 h174 h45 h188 h189).1
  have h191 : NE K D := («lemma:betweennotequal» A K D h30).1
  have h192 : CO A K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))
  have h193 : CO K A D := («lemma:collinearorder» A K D h192).1
  have h194 : CO K A K := Or.inr (Or.inl h121)
  have h195 : NC K D F := «lemma:NChelper» K A F K D h93 h194 h193 h191
  have h196 : NC K F D := («lemma:NCorder» K D F h195).2.2.2.1
  have h197 : NC F K D := («lemma:NCorder» K F D h196).1
  have h198 : NC K D G := «lemma:NChelper» K A G K D h185 h194 h193 h191
  have h199 : NC K G D := («lemma:NCorder» K D G h198).2.2.2.1
  have h206 : ¬(F = D) := by
    intro h200
    have h201 : D = F := «lemma:equalitysymmetric» F D h200
    have h202 : BE A K F := by subst h200; exact h30
    have h203 : CO A K F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h202))))
    have h204 : CO K A F := («lemma:collinearorder» A K F h203).1
    have h205 : NC K A F := h93
    exact nc_co_false h205 h204
  have h207 : NE F D := h206
  have h214 : ¬(G = D) := by
    intro h208
    have h209 : D = G := «lemma:equalitysymmetric» G D h208
    have h210 : BE A K G := by subst h208; exact h30
    have h211 : CO A K G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h210))))
    have h212 : CO K A G := («lemma:collinearorder» A K G h211).1
    have h213 : NC K A G := h184.2.2
    exact nc_co_false h213 h212
  have h215 : NE G D := h214
  have h216 : RR A F D := «lemma:III.31A» J K P Q F A D h1 h5 h2 h32 h30 h59 h207
  have h217 : RR A G D := «lemma:III.31A» J K P Q G A D h1 h6 h2 h32 h30 h57 h215
  have h218 : EE A D A D := «cn:congruencereflexive» A D
  have h219 : EE F D G D := «lemma:hypotenuseleg» A F D A G D h216 h217 h218 h74
  have h220 : EE K D K D := «cn:congruencereflexive» K D
  have h221 : TR K F D := h196
  have h222 : TR K G D := h199
  have h223 : EA F K D G K D := («proposition:08» K F D K G D h221 h222 h46 h220 h219).1
  have h243 : ¬(RA K A M) := by
    intro h224
    have h225 : EA F K A F K A := «lemma:equalanglesreflexive» F K A h77
    have h226 : EA F K A F K M := «lemma:equalangleshelper» F K A F K A F M h225 h162 h224
    have h227 : NC A K G := («lemma:NCorder» K A G h185).1
    have h228 : G = G := «cn:equalityreflexive» G
    have h229 : (BE K G G) ∨ (G = G) ∨ (BE K G G) := Or.inr (Or.inl h228)
    have h230 : RA K G G := «lemma:ray4» K G G (Or.inr (Or.inl h228)) h25
    have h231 : EA A K G A K G := «lemma:equalanglesreflexive» A K G h227
    have h232 : EA A K G M K G := «lemma:equalangleshelper» A K G A K G M G h231 h224 h230
    have h233 : AO F K A F K G := ⟨F, M, G, h181, h162, h230, h226⟩
    have h234 : EA A K B F K G := «lemma:equalanglessymmetric» F K G A K B h190
    have h235 : AO F K A A K B := «lemma:angleorderrespectscongruence» F K A F K G A K B h233 h234
    have h236 : AO A K B A K F := ⟨A, W, F, h118, h159, h162, h167⟩
    have h237 : AO F K A A K F := «lemma:angleordertransitive» F K A A K B A K F h235 h236
    have h238 : NC A K F := («lemma:NCorder» K A F h93).1
    have h239 : EA A K F F K A := «lemma:ABCequalsCBA» A K F h238
    have h240 : EA F K A A K F := «lemma:equalanglessymmetric» A K F F K A h239
    have h241 : AO F K A F K A := «lemma:angleorderrespectscongruence» F K A A K F F K A h237 h240
    have h242 : ¬(AO F K A F K A) := «lemma:angletrichotomy» F K A F K A h241
    exact h242 h241
  have h249 : ¬(K = M) := by
    intro h244
    have h245 : M = K := «lemma:equalitysymmetric» K M h244
    have h246 : BE F K G := by subst h244; exact h181
    have h247 : CO F K G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h246))))
    have h248 : NC F K G := h81
    exact nc_co_false h248 h247
  have h250 : NE K M := h249
  have h256 : ¬(A = M) := by
    intro h251
    have h252 : M = A := «lemma:equalitysymmetric» A M h251
    have h253 : BE F A G := by subst h251; exact h181
    have h254 : CO F A G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h253))))
    have h255 : NC F A G := h75
    exact nc_co_false h255 h254
  have h257 : NE A M := h256
  have h258 : (K = A) ∨ (K = M) ∨ (A = M) ∨ (BE A K M) ∨ (BE K A M) ∨ (BE K M A) := h182
  have h259 : (BE A K M) ∨ (BE K A M) ∨ (BE K M A) := Or.elim h258 (fun h => False.elim (h22 h)) (fun h => Or.elim h (fun h => False.elim (h250 h)) (fun h => Or.elim h (fun h => False.elim (h257 h)) (fun h => Or.elim h (fun h => Or.inl h) (fun h => Or.elim h (fun h => Or.inr (Or.inl h)) (fun h => (fun h => Or.inr (Or.inr (h))) h)))))
  have h294 : DA A K B F K D := by
    rcases h259 with h261 | h280 | h287
    · have h262 : RA K D M := ⟨A, h261, h30⟩
      have h263 : EA F K D F K D := «lemma:equalanglesreflexive» F K D h197
      have h264 : EA F K D F K M := «lemma:equalangleshelper» F K D F K D F M h263 h162 h262
      have h265 : NC D K G := («lemma:NCorder» K D G h198).1
      have h266 : G = G := «cn:equalityreflexive» G
      have h267 : (BE K G G) ∨ (G = G) ∨ (BE K G G) := Or.inr (Or.inl h266)
      have h268 : RA K G G := «lemma:ray4» K G G (Or.inr (Or.inl h266)) h25
      have h269 : EA D K G D K G := «lemma:equalanglesreflexive» D K G h265
      have h270 : EA D K G M K G := «lemma:equalangleshelper» D K G D K G M G h269 h262 h268
      have h271 : AS F K D D K G F K G := ⟨M, h264, h270, h181⟩
      have h272 : NC G K D := («lemma:NCorder» K G D h199).1
      have h273 : EA G K D D K G := «lemma:ABCequalsCBA» G K D h272
      have h274 : EA F K D D K G := «lemma:equalanglestransitive» F K D G K D D K G h223 h273
      have h275 : DA F K G F K D := «lemma:sumofequalsisdouble» F K D D K G F K G h274 h271
      have h276 : AS F K D F K D F K G := «lemma:doublesum2» F K G F K D h275
      have h277 : AS F K D F K D A K B := «lemma:anglesumcongruence» F K D F K D F K G A K B h276 h190
      have h278 : DA A K B F K D := «lemma:doublesum» F K D A K B h277
      exact h278
    · have h285 : DA A K B F K D := by
        have hf : (¬(DA A K B F K D)) → False := by
          intro h281
          have h282 : (BE K M A) ∨ (M = A) ∨ (BE K A M) := Or.inr (Or.inr (h280))
          have h283 : RA K A M := «lemma:ray4» K M A (Or.inr (Or.inr (h280))) h157
          have h284 : ¬(RA K A M) := h243
          exact h284 h283
        exact Classical.byContradiction hf
      exact h285
    · have h292 : DA A K B F K D := by
        have hf : (¬(DA A K B F K D)) → False := by
          intro h288
          have h289 : (BE K M A) ∨ (M = A) ∨ (BE K A M) := Or.inl h287
          have h290 : RA K A M := «lemma:ray4» K M A (Or.inl h287) h157
          have h291 : ¬(RA K A M) := h243
          exact h291 h290
        exact Classical.byContradiction hf
      exact h292
  obtain ⟨R, h295⟩ := «proposition:01» K D h191
  have h296 : EL K D R := h295.1
  have h297 : TR K D R := h295.2
  have h298 : (EE K D D R) ∧ (EE D R R K) := h296
  have h299 : EE K D D R := h298.1
  have h300 : EE D R R K := h298.2
  have h301 : NC K D R := h297
  have h302 : NC R K D := («lemma:NCorder» K D R h301).2.2.1
  have h303 : NC K D B := «lemma:NChelper» K A B K D h172 h194 h193 h191
  obtain ⟨N, S, h304⟩ := «proposition:23C» K D R K D B h191 h302 h303
  have h305 : RA K D S := h304.1
  have h306 : EA N K S R K D := h304.2.1
  have h307 : SS N B K D := h304.2.2
  have h308 : NE N K := («lemma:angledistinct» N K S R K D h306).1
  have h309 : NE K N := «lemma:inequalitysymmetric» N K h308
  obtain ⟨C, h310⟩ := «lemma:layoff» K N K D h309 h191
  have h311 : RA K N C := h310.1
  have h312 : EE K C K D := h310.2
  have h313 : EA R K D N K S := «lemma:equalanglessymmetric» N K S R K D h306
  have h314 : RA K S D := «lemma:ray5» K D S h305
  have h315 : EA R K D C K D := «lemma:equalangleshelper» R K D N K S C D h313 h311 h314
  have h316 : EA C K D R K D := «lemma:equalanglessymmetric» R K D C K D h315
  have h317 : EE K D R K := «lemma:congruencetransitive» K D D R R K h299 h300
  have h318 : EE K D K R := («lemma:congruenceflip» K D R K h317).2.2
  have h319 : EE K C K R := «lemma:congruencetransitive» K C K D K R h312 h318
  have h320 : EE C D R D := («proposition:04» K C K R D D h319 h220 h316).1
  have h321 : EE R D D R := «cn:equalityreverse» R D
  have h322 : EE D R K D := «lemma:congruencesymmetric» K D D R h299
  have h323 : EE C D D R := «lemma:congruencetransitive» C D R D D R h320 h321
  have h324 : EE C D K D := «lemma:congruencetransitive» C D D R K D h323 h322
  have h325 : EE K C P Q := «lemma:congruencetransitive» K C K D P Q h312 h31
  have h326 : ON C J := ⟨P, Q, K, h1, h325, h26⟩
  have h327 : SS B N K D := («lemma:samesidesymmetric» N B K D h307).1
  have h328 : CO K K D := Or.inl h121
  have h329 : SS B C K D := «lemma:sameside2» B N K D K C h327 h328 h311
  have h330 : SS C B K D := («lemma:samesidesymmetric» B C K D h329).1
  have h331 : CO K D A := («lemma:collinearorder» A K D h192).2.1
  have h332 : SS C B K A := «lemma:samesidecollinear» C B K D A h330 h331 h157
  have h333 : NC C K D := «lemma:equalanglesNC» R K D C K D h315
  have h334 : NC K C D := («lemma:NCorder» C K D h333).1
  have h335 : NC K D C := («lemma:NCorder» C K D h333).2.1
  have h336 : TR C K D := h333
  have h337 : TR K C D := h334
  have h338 : EE K D C D := «lemma:congruencesymmetric» C D K D h324
  have h339 : EE K C C D := «lemma:congruencetransitive» K C K D C D h312 h338
  have h340 : EE C K C D := («lemma:congruenceflip» K C C D h339).2.1
  have h341 : IS C K D := ⟨h336, h340⟩
  have h342 : EA C K D C D K := «proposition:05» C K D h341
  have h343 : IS K C D := ⟨h337, h312⟩
  have h344 : EA K C D K D C := «proposition:05» K C D h343
  have h345 : NC C D K := («lemma:NCorder» K C D h334).2.1
  have h346 : TR C D K := h345
  have h347 : BE D K A := «axiom:betweennesssymmetry» A K D h30
  have h348 : AS K C D C D K C K A := «proposition:32» C D K A h346 h347
  have h349 : NC K D C := h335
  have h350 : EA K D C C D K := «lemma:ABCequalsCBA» K D C h349
  have h351 : EA K C D C D K := «lemma:equalanglestransitive» K C D K D C C D K h344 h350
  have h352 : EA C D K C K D := «lemma:equalanglessymmetric» C K D C D K h342
  have h353 : EA K C D C K D := «lemma:equalanglestransitive» K C D C D K C K D h351 h352
  have h354 : AS C K D C K D C K A := «lemma:anglesumrespectscongruence» K C D C D K C K A C K D C K D h348 h353 h352
  have h355 : DA C K A C K D := «lemma:doublesum» C K D C K A h354
  have h356 : EA C K D C K D := «lemma:equalanglesreflexive» C K D h333
  have h357 : AC C K D := «lemma:halfangleisacute» C K D C K D C K A h354 h356
  have h358 : AS C D K C D K C K A := «lemma:anglesumrespectscongruence» C K D C K D C K A C D K C D K h354 h342 h342
  have h359 : EA C D K C D K := «lemma:equalanglesreflexive» C D K h345
  have h360 : AC C D K := «lemma:halfangleisacute» C D K C D K C K A h358 h359
  obtain ⟨n, h361⟩ := «proposition:12» K D C h191 h349
  have h362 : BE K n D := «lemma:footbetween» C n K D h361 h357 h360
  obtain ⟨j, h363⟩ := id h361
  have h364 : CO K D n := h363.2.1
  have h365 : CO K D j := h363.2.2.1
  have h366 : RR j n C := h363.2.2.2
  have h367 : CO K D K := Or.inr (Or.inl h121)
  have h368 : D = D := «cn:equalityreflexive» D
  have h369 : CO K D D := Or.inr (Or.inr (Or.inl h368))
  have h370 : NE K n := («lemma:betweennotequal» K n D h362).2.1
  have h371 : NE n D := («lemma:betweennotequal» K n D h362).1
  have h372 : NE D n := «lemma:inequalitysymmetric» n D h371
  have h373 : CO j n K := «lemma:collinear5» K D j n K h191 h365 h364 h367
  have h374 : CO j n D := «lemma:collinear5» K D j n D h191 h365 h364 h369
  have h375 : RR K n C := «lemma:collinearright» j n C K h366 h373 h370
  have h376 : RR D n C := «lemma:collinearright» j n C D h366 h374 h372
  have h377 : RR C n K := «lemma:8.2» K n C h375
  have h378 : RR C n D := «lemma:8.2» D n C h376
  have h379 : NC C n K := «lemma:rightangleNC» C n K h377
  have h380 : NE C n := («lemma:NCdistinct» C n K h379).1
  have h381 : NE n C := «lemma:inequalitysymmetric» C n h380
  obtain ⟨L, h382⟩ := «lemma:extension» C n n C h380 h381
  have h383 : BE C n L := h382.1
  have h384 : EE n L n C := h382.2
  have h385 : EE n C n L := «lemma:congruencesymmetric» n L n C h384
  have h386 : EE C n n L := («lemma:congruenceflip» n C n L h385).2.1
  have h387 : EE C K L K := «lemma:rightreverse» C n K L h377 h383 h386
  have h388 : EE C D L D := «lemma:rightreverse» C n D L h378 h383 h386
  have h389 : EE K C K L := («lemma:congruenceflip» C K L K h387).1
  have h390 : EE K L K C := «lemma:congruencesymmetric» K C K L h389
  have h391 : EE K L P Q := «lemma:congruencetransitive» K L K C P Q h390 h325
  have h392 : ON L J := ⟨P, Q, K, h1, h391, h26⟩
  have h393 : NE n L := («lemma:betweennotequal» C n L h383).1
  have h394 : CO C n L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h383))))
  have h395 : CO n L C := («lemma:collinearorder» C n L h394).2.1
  have h401 : NC K D L := by
    have hf : (CO K D L) → False := by
      intro h396
      have h397 : CO n L K := «lemma:collinear5» K D n L K h191 h364 h396 h367
      have h398 : CO n L D := «lemma:collinear5» K D n L D h191 h364 h396 h369
      have h399 : CO K D C := «lemma:collinear5» n L K D C h393 h397 h398 h395
      have h400 : NC K D C := h335
      exact nc_co_false h400 h399
    exact nc_of_not_co hf
  have h402 : NC K L D := («lemma:NCorder» K D L h401).2.2.2.1
  have h403 : TR K L D := h402
  have h404 : EA C K D L K D := («proposition:08» K C D K L D h337 h403 h389 h220 h388).1
  have h405 : C = C := «cn:equalityreflexive» C
  have h406 : (BE K C C) ∨ (C = C) ∨ (BE K C C) := Or.inr (Or.inl h405)
  have h407 : NE K C := («lemma:NCdistinct» K C D h334).1
  have h408 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl h405)) h407
  have h409 : (BE K n D) ∨ (n = D) ∨ (BE K D n) := Or.inl h362
  have h410 : RA K D n := «lemma:ray4» K n D (Or.inl h362) h191
  have h411 : EA C K D C K n := «lemma:equalangleshelper» C K D C K D C n h356 h408 h410
  have h412 : NC D K L := («lemma:NCorder» K D L h401).1
  have h413 : EA D K L D K L := «lemma:equalanglesreflexive» D K L h412
  have h414 : L = L := «cn:equalityreflexive» L
  have h415 : NE K L := («lemma:NCdistinct» K L D h402).1
  have h416 : (BE K L L) ∨ (L = L) ∨ (BE K L L) := Or.inr (Or.inl h414)
  have h417 : RA K L L := «lemma:ray4» K L L (Or.inr (Or.inl h414)) h415
  have h418 : EA D K L n K L := «lemma:equalangleshelper» D K L D K L n L h413 h410 h417
  have h419 : AS C K D D K L C K L := ⟨n, h411, h418, h383⟩
  have h420 : NC L K D := («lemma:NCorder» K L D h402).1
  have h421 : EA L K D D K L := «lemma:ABCequalsCBA» L K D h420
  have h422 : EA C K D D K L := «lemma:equalanglestransitive» C K D L K D D K L h404 h421
  have h423 : DA C K L C K D := «lemma:sumofequalsisdouble» C K D D K L C K L h422 h419
  have h424 : AS C K D C K D C K L := «lemma:doublesum2» C K L C K D h423
  have h425 : EA C K L C K A := «lemma:angleaddition» C K D C K D C K L C K D C K D C K A h424 h356 h356 h354
  have h426 : EE K C K C := «cn:congruencereflexive» K C
  have h427 : EE K L K A := «lemma:congruencetransitive» K L P Q K A h391 h33
  have h428 : EE C L C A := («proposition:04» K C K C L A h426 h427 h425).1
  have h429 : EA D K C D K L := «lemma:equalanglesflip» C K D L K D h404
  have h430 : SU D K C C A := ⟨h408, h347⟩
  have h431 : SU D K L L A := ⟨h417, h347⟩
  have h432 : EA C K A L K A := «lemma:supplements» D K C D K L C A L A h429 h430 h431
  have h433 : EE K A K A := «cn:congruencereflexive» K A
  have h434 : EE C A L A := («proposition:04» K C K L A A h389 h433 h432).1
  have h435 : EE C A C L := «lemma:congruencesymmetric» C L C A h428
  have h436 : EE A C C L := («lemma:congruenceflip» C A C L h435).2.1
  have h437 : EE C L L A := «lemma:congruencetransitive» C L C A L A h428 h434
  have h438 : NC A F K := («lemma:NCorder» K A F h93).2.1
  have h439 : SS K K A F := «lemma:samesidereflexive» A F K h438
  have h440 : (BE A D K) ∨ (D = K) ∨ (BE A K D) := Or.inr (Or.inr (h30))
  have h441 : RA A K D := «lemma:ray4» A D K (Or.inr (Or.inr (h30))) h27
  have h442 : CO A A F := Or.inl h97
  have h443 : SS K D A F := «lemma:sameside2» K K A F A D h439 h442 h441
  have h444 : DA A K F A D F := «lemma:III.20D» J K P Q D A F h1 h32 h2 h5 h443
  have h445 : EA A K B A D F := «lemma:anglebisectorunique» A K F A K B A D F h179 h444
  have h446 : NE A D := («lemma:betweennotequal» A K D h30).2.2
  have h447 : NE D A := «lemma:inequalitysymmetric» A D h446
  have h448 : (BE D K A) ∨ (K = A) ∨ (BE D A K) := Or.inl h347
  have h449 : RA D A K := «lemma:ray4» D K A (Or.inl h347) h447
  have h450 : NC A D F := «lemma:NChelper» K D F A D h195 h331 h369 h446
  have h451 : EA A D F A D F := «lemma:equalanglesreflexive» A D F h450
  have h452 : NE D F := «lemma:inequalitysymmetric» F D h207
  have h453 : (BE D F F) ∨ (F = F) ∨ (BE D F F) := Or.inr (Or.inl h160)
  have h454 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl h160)) h452
  have h455 : EA A D F K D F := «lemma:equalangleshelper» A D F A D F K F h451 h449 h454
  have h456 : EA A K B K D F := «lemma:equalanglestransitive» A K B A D F K D F h445 h455
  have h457 : AS F K D F K D A K B := «lemma:doublesum2» A K B F K D h294
  obtain ⟨e, h458⟩ := id h457
  have h459 : EA F K D A K e := h458.1
  have h460 : BE A e B := h458.2.2
  have h461 : AO F K D A K B := ⟨A, e, B, h460, h159, h165, h459⟩
  have h462 : EA K D F A K B := «lemma:equalanglessymmetric» A K B K D F h456
  have h463 : AO F K D K D F := «lemma:angleorderrespectscongruence» F K D A K B K D F h461 h462
  have h464 : NC D K F := («lemma:NCorder» K D F h195).1
  have h465 : EA D K F F K D := «lemma:ABCequalsCBA» D K F h464
  have h466 : AO D K F K D F := «lemma:angleorderrespectscongruence2» F K D K D F D K F h463 h465
  have h467 : NC F D K := («lemma:NCorder» K F D h196).2.1
  have h468 : EA F D K K D F := «lemma:ABCequalsCBA» F D K h467
  have h469 : AO D K F F D K := «lemma:angleorderrespectscongruence» D K F K D F F D K h466 h468
  have h470 : TR F D K := h467
  have h471 : LT F D F K := «proposition:19» F D K h470 h469
  have h472 : EE F K K D := («lemma:congruenceflip» K F K D h48).2.1
  have h473 : EE F K C D := «lemma:congruencetransitive» F K K D C D h472 h338
  have h474 : LT F D C D := «lemma:lessthancongruence» F D F K C D h471 h473
  have h475 : EE K C K F := «lemma:congruencetransitive» K C P Q K F h325 h35
  have h476 : AO F K D C K D := «proposition:25» K C D K F D h337 h221 h475 h220 h474
  have h477 : NC A B K := («lemma:NCorder» K A B h172).2.1
  have h478 : SS K K A B := «lemma:samesidereflexive» A B K h477
  have h479 : CO A A B := Or.inl h97
  have h480 : SS K D A B := «lemma:sameside2» K K A B A D h478 h479 h441
  have h481 : DA A K B A D B := «lemma:III.20D» J K P Q D A B h1 h32 h2 h4 h480
  have h482 : EA F K D A D B := «lemma:anglebisectorunique» A K B F K D A D B h294 h481
  have h483 : NC A D B := «lemma:NChelper» K D B A D h303 h331 h369 h446
  have h484 : EA A D B A D B := «lemma:equalanglesreflexive» A D B h483
  have h485 : NC K D B := h303
  have h486 : NE D B := («lemma:NCdistinct» K D B h485).2.1
  have h487 : (BE D B B) ∨ (B = B) ∨ (BE D B B) := Or.inr (Or.inl h163)
  have h488 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl h163)) h486
  have h489 : EA A D B K D B := «lemma:equalangleshelper» A D B A D B K B h484 h449 h488
  have h490 : EA F K D K D B := «lemma:equalanglestransitive» F K D A D B K D B h482 h489
  have h491 : AO A K B A K F := ⟨A, W, F, h118, h159, h162, h167⟩
  have h492 : SU A K F F D := ⟨h162, h30⟩
  have h493 : SU A K B B D := ⟨h165, h30⟩
  have h494 : AO F K D B K D := «lemma:supplementinequality» A K F F D A K B B D h492 h493 h491
  have h495 : EA K D B F K D := «lemma:equalanglessymmetric» F K D K D B h490
  have h496 : AO K D B B K D := «lemma:angleorderrespectscongruence2» F K D B K D K D B h494 h495
  have h497 : NC B K D := («lemma:NCorder» K D B h485).2.2.1
  have h498 : TR B K D := h497
  have h499 : LT B K B D := «proposition:19» B K D h498 h496
  have h500 : EE B K K D := («lemma:congruenceflip» K B K D h44).2.1
  have h501 : EE B K C D := «lemma:congruencetransitive» B K K D C D h500 h338
  have h502 : LT C D B D := «lemma:lessthancongruence2» B K B D C D h499 h501
  have h503 : NC K B D := («lemma:NCorder» B K D h497).1
  have h504 : TR K B D := h503
  have h505 : EE P Q K C := «lemma:congruencesymmetric» K C P Q h325
  have h506 : EE K B K C := «lemma:congruencetransitive» K B P Q K C h18 h505
  have h507 : AO C K D B K D := «proposition:25» K B D K C D h504 h337 h506 h220 h502
  have h508 : NC D K C := («lemma:NCorder» K D C h349).1
  have h509 : EA D K C C K D := «lemma:ABCequalsCBA» D K C h508
  have h510 : AO D K C B K D := «lemma:angleorderrespectscongruence2» C K D B K D D K C h507 h509
  have h511 : NC D K B := («lemma:NCorder» K D B h485).1
  have h512 : EA D K B B K D := «lemma:ABCequalsCBA» D K B h511
  have h513 : EA B K D D K B := «lemma:equalanglessymmetric» D K B B K D h512
  have h514 : AO D K C D K B := «lemma:angleorderrespectscongruence» D K C B K D D K B h510 h512
  have h515 : SU D K B B A := ⟨h165, h347⟩
  have h516 : AO B K A C K A := «lemma:supplementinequality» D K B B A D K C C A h515 h430 h514
  have h517 : NC A K B := h85
  have h518 : EA A K B B K A := «lemma:ABCequalsCBA» A K B h517
  have h519 : AO A K B C K A := «lemma:angleorderrespectscongruence2» B K A C K A A K B h516 h518
  have h520 : NC C K A := «lemma:anglesumNC» C D K C D K C K A h358
  have h521 : NC A K C := («lemma:NCorder» C K A h520).2.2.2.2
  have h522 : EA A K C C K A := «lemma:ABCequalsCBA» A K C h521
  have h523 : EA C K A A K C := «lemma:equalanglessymmetric» A K C C K A h522
  have h524 : AO A K B A K C := «lemma:angleorderrespectscongruence» A K B C K A A K C h519 h522
  have h525 : AO D K F C K D := «lemma:angleorderrespectscongruence2» F K D C K D D K F h476 h465
  have h526 : EA C K D D K C := «lemma:equalanglessymmetric» D K C C K D h509
  have h527 : AO D K F D K C := «lemma:angleorderrespectscongruence» D K F C K D D K C h525 h509
  have h528 : SU D K F F A := ⟨h162, h347⟩
  have h529 : AO C K A F K A := «lemma:supplementinequality» D K C C A D K F F A h430 h528 h527
  have h530 : AO A K C F K A := «lemma:angleorderrespectscongruence2» C K A F K A A K C h529 h522
  have h531 : NC A K F := («lemma:NCorder» K A F h93).1
  have h532 : EA A K F F K A := «lemma:ABCequalsCBA» A K F h531
  have h533 : EA F K A A K F := «lemma:equalanglessymmetric» A K F F K A h532
  have h534 : AO A K C A K F := «lemma:angleorderrespectscongruence» A K C F K A A K F h530 h532
  have h535 : SS B C K A := («lemma:samesidesymmetric» C B K A h332).1
  have h536 : AS A K B B K C A K C := «lemma:lessanglesum» A K B C h524 h535
  have h537 : SS C F K A := «lemma:samesidetransitive» C B K A F h332 h116
  have h538 : AS A K C C K F A K F := «lemma:lessanglesum» A K C F h534 h537
  have h539 : SS F C K A := («lemma:samesidesymmetric» C F K A h537).1
  have h540 : NE K D := h191
  have h541 : SS F C K D := «lemma:samesidecollinear» F C K A D h539 h193 h540
  have h542 : AS D K F F K C D K C := «lemma:lessanglesum» D K F C h527 h541
  have h543 : EA F K D D K F := «lemma:ABCequalsCBA» F K D h197
  have h544 : AS D K F D K F A K B := «lemma:anglesumrespectscongruence» F K D F K D A K B D K F D K F h457 h543 h543
  have h545 : EA C K D D K C := «lemma:ABCequalsCBA» C K D h333
  have h546 : AS D K C D K C C K A := «lemma:anglesumrespectscongruence» C K D C K D C K A D K C D K C h354 h545 h545
  have h547 : EA C K A A K C := «lemma:ABCequalsCBA» C K A h520
  have h548 : AS D K C D K C A K C := «lemma:anglesumcongruence» D K C D K C C K A A K C h546 h547
  have h549 : AS B K C A K B A K C := («lemma:anglesumcommutative» A K B B K C A K C h536).2
  obtain ⟨r, s, t, h550⟩ := «lemma:anglesumassociative3» D K F D K F A K B B K C A K C h544 h549
  have h551 : AS D K F B K C r s t := («lemma:anglesumcommutative» B K C D K F r s t h550).2
  have h552 : AS D K F r s t A K C := «lemma:anglesumassociative» D K F D K F A K B B K C A K C r s t h544 h536 h551
  have h553 : AS F K C D K F D K C := («lemma:anglesumcommutative» D K F F K C D K C h542).2
  obtain ⟨u, v, w, h554⟩ := «lemma:anglesumassociative3» F K C D K F D K C D K C A K C h553 h548
  have h555 : AS F K C D K C u v w := («lemma:anglesumcommutative» D K C F K C u v w h554).2
  have h556 : AS D K F u v w A K C := «lemma:anglesumassociative» D K F F K C D K C D K C A K C u v w h542 h548 h555
  have h557 : EA r s t u v w := «lemma:anglesubtraction» D K F r s t A K C u v w h552 h556
  obtain ⟨x, y, z, h558⟩ := «lemma:anglesumassociative3» F K C D K F D K C F K C u v w h553 h555
  have h559 : AS x y z D K F u v w := «lemma:anglesumassociative2» F K C D K F D K C F K C u v w x y z D K C h553 h555 h558 h542
  have h560 : AS D K F x y z u v w := («lemma:anglesumcommutative» x y z D K F u v w h559).2
  have h561 : EA u v w r s t := «lemma:equalanglessymmetric» r s t u v w h557
  have h562 : AS D K F x y z r s t := «lemma:anglesumcongruence» D K F x y z u v w r s t h560 h561
  have h563 : EA B K C x y z := «lemma:anglesubtraction» D K F B K C r s t x y z h551 h562
  have h564 : EA x y z B K C := «lemma:equalanglessymmetric» B K C x y z h563
  have h565 : AS F K C F K C B K C := «lemma:anglesumcongruence» F K C F K C x y z B K C h558 h564
  have h566 : DA B K C F K C := «lemma:doublesum» F K C B K C h565
  have h567 : NC B K C := «lemma:anglesumNC» F K C F K C B K C h565
  obtain ⟨O, h568⟩ := «proposition:09» B K C h567
  have h569 : EA B K O O K C := h568.1
  have h570 : IA B K C O := h568.2
  have h571 : NE K O := («lemma:angledistinct» B K O O K C h569).2.1
  obtain ⟨E, h572⟩ := «lemma:layoff» K O P Q h571 h26
  have h573 : RA K O E := h572.1
  have h574 : EE K E P Q := h572.2
  have h575 : ON E J := ⟨P, Q, K, h1, h574, h26⟩
  obtain ⟨g, h, h576⟩ := id h570
  have h577 : RA K B g := h576.1
  have h578 : RA K C h := h576.2.1
  have h579 : BE g O h := h576.2.2
  have h580 : EA O K C B K O := «lemma:equalanglessymmetric» B K O O K C h569
  have h581 : NC B K O := «lemma:equalanglesNC» O K C B K O h580
  have h582 : NC O K C := «lemma:equalanglesNC» B K O O K C h569
  have h583 : EA B K O B K O := «lemma:equalanglesreflexive» B K O h581
  have h584 : O = O := «cn:equalityreflexive» O
  have h585 : (BE K O O) ∨ (O = O) ∨ (BE K O O) := Or.inr (Or.inl h584)
  have h586 : RA K O O := «lemma:ray4» K O O (Or.inr (Or.inl h584)) h571
  have h587 : EA B K O g K O := «lemma:equalangleshelper» B K O B K O g O h583 h577 h586
  have h588 : EA O K C O K C := «lemma:equalanglesreflexive» O K C h582
  have h589 : EA O K C O K h := «lemma:equalangleshelper» O K C O K C O h h588 h586 h578
  have h590 : AS B K O O K C g K h := ⟨O, h587, h589, h579⟩
  have h591 : EA B K C B K C := «lemma:equalanglesreflexive» B K C h567
  have h592 : EA B K C g K h := «lemma:equalangleshelper» B K C B K C g h h591 h577 h578
  have h593 : EA g K h B K C := «lemma:equalanglessymmetric» B K C g K h h592
  have h594 : AS B K O O K C B K C := «lemma:anglesumcongruence» B K O O K C g K h B K C h590 h593
  have h595 : DA B K C B K O := «lemma:sumofequalsisdouble» B K O O K C B K C h569 h594
  have h596 : EA B K O F K C := «lemma:anglebisectorunique» B K C B K O F K C h595 h566
  have h597 : EA B K O B K E := «lemma:equalangleshelper» B K O B K O B E h583 h165 h573
  have h598 : EA B K E B K O := «lemma:equalanglessymmetric» B K O B K E h597
  have h599 : EA B K E F K C := «lemma:equalanglestransitive» B K E B K O F K C h598 h596
  have h600 : EA O K C E K C := «lemma:equalangleshelper» O K C O K C E C h588 h573 h408
  have h601 : EA E K C O K C := «lemma:equalanglessymmetric» O K C E K C h600
  have h602 : EA E K C B K O := «lemma:equalanglestransitive» E K C O K C B K O h601 h580
  have h603 : EA E K C F K C := «lemma:equalanglestransitive» E K C B K O F K C h602 h596
  have h604 : AS B K E E K C B K C := «lemma:anglesumrespectscongruence» B K O O K C B K C B K E E K C h594 h597 h600
  have h605 : EE P Q K E := «lemma:congruencesymmetric» K E P Q h574
  have h606 : EE K E K C := «lemma:congruencetransitive» K E P Q K C h574 h505
  have h607 : EE K E K F := «lemma:congruencetransitive» K E K C K F h606 h475
  have h608 : EE B E F C := («proposition:04» K B K F E C h43 h606 h599).1
  have h609 : EE E C F C := («proposition:04» K E K F C C h607 h426 h603).1
  have h610 : AS C K F A K C A K F := («lemma:anglesumcommutative» A K C C K F A K F h538).2
  obtain ⟨l, m, o, h611⟩ := «lemma:anglesumassociative3» B K C A K B A K C C K F A K F h549 h610
  have h612 : AS B K C C K F l m o := («lemma:anglesumcommutative» C K F B K C l m o h611).2
  have h613 : AS A K B l m o A K F := «lemma:anglesumassociative» A K B B K C A K C C K F A K F l m o h536 h538 h612
  have h614 : EA l m o B K F := «lemma:anglesubtraction» A K B l m o A K F B K F h613 h171
  have h615 : AS B K C C K F B K F := «lemma:anglesumcongruence» B K C C K F l m o B K F h612 h614
  have h616 : NC K B A := h117.2.2
  obtain ⟨c, d, h617⟩ := «proposition:23C» K B B K C A h23 h567 h616
  have h618 : RA K B d := h617.1
  have h619 : EA c K d B K C := h617.2.1
  have h620 : SS c A K B := h617.2.2
  have h621 : NE c K := («lemma:angledistinct» c K d B K C h619).1
  have h622 : NE K c := «lemma:inequalitysymmetric» c K h621
  obtain ⟨X, h623⟩ := «lemma:layoff» K c P Q h622 h26
  have h624 : RA K c X := h623.1
  have h625 : EE K X P Q := h623.2
  have h626 : ON X J := ⟨P, Q, K, h1, h625, h26⟩
  have h627 : EA B K C c K d := «lemma:equalanglessymmetric» c K d B K C h619
  have h628 : RA K d B := «lemma:ray5» K B d h618
  have h629 : EA B K C X K B := «lemma:equalangleshelper» B K C c K d X B h627 h624 h628
  have h630 : NC X K B := «lemma:equalanglesNC» B K C X K B h629
  have h631 : NC B K X := («lemma:NCorder» X K B h630).2.2.2.2
  have h632 : EA B K X X K B := «lemma:ABCequalsCBA» B K X h631
  have h633 : EA X K B B K C := «lemma:equalanglessymmetric» B K C X K B h629
  have h634 : EA B K X B K C := «lemma:equalanglestransitive» B K X X K B B K C h632 h633
  have h635 : SS A c K B := («lemma:samesidesymmetric» c A K B h620).1
  have h636 : CO K K B := Or.inl h121
  have h637 : SS A X K B := «lemma:sameside2» A c K B K X h635 h636 h624
  have h638 : SS X A K B := («lemma:samesidesymmetric» A X K B h637).1
  obtain ⟨q, h639⟩ := id h615
  have h640 : EA B K C B K q := h639.1
  have h641 : BE B q F := h639.2.2
  have h642 : AO B K C B K F := ⟨B, q, F, h641, h165, h162, h640⟩
  have h643 : EA B K F A K B := «lemma:equalanglessymmetric» A K B B K F h178
  have h644 : EA A K B B K A := «lemma:ABCequalsCBA» A K B h517
  have h645 : EA B K F B K A := «lemma:equalanglestransitive» B K F A K B B K A h643 h644
  have h646 : EA B K A B K F := «lemma:equalanglessymmetric» B K F B K A h645
  have h647 : AO B K X B K F := «lemma:angleorderrespectscongruence2» B K C B K F B K X h642 h634
  have h648 : AO B K X B K A := «lemma:angleorderrespectscongruence» B K X B K F B K A h647 h646
  have h649 : AS B K X X K A B K A := «lemma:lessanglesum» B K X A h648 h638
  have h650 : EA F K C B K E := «lemma:equalanglessymmetric» B K E F K C h599
  have h651 : NC B K E := «lemma:equalanglesNC» F K C B K E h650
  obtain ⟨a, b, h652⟩ := «proposition:23C» K B B K E A h23 h651 h616
  have h653 : RA K B b := h652.1
  have h654 : EA a K b B K E := h652.2.1
  have h655 : SS a A K B := h652.2.2
  have h656 : NE a K := («lemma:angledistinct» a K b B K E h654).1
  have h657 : NE K a := «lemma:inequalitysymmetric» a K h656
  obtain ⟨Y, h658⟩ := «lemma:layoff» K a P Q h657 h26
  have h659 : RA K a Y := h658.1
  have h660 : EE K Y P Q := h658.2
  have h661 : ON Y J := ⟨P, Q, K, h1, h660, h26⟩
  have h662 : EA B K E a K b := «lemma:equalanglessymmetric» a K b B K E h654
  have h663 : RA K b B := «lemma:ray5» K B b h653
  have h664 : EA B K E Y K B := «lemma:equalangleshelper» B K E a K b Y B h662 h659 h663
  have h665 : NC Y K B := «lemma:equalanglesNC» B K E Y K B h664
  have h666 : NC B K Y := («lemma:NCorder» Y K B h665).2.2.2.2
  have h667 : EA B K Y Y K B := «lemma:ABCequalsCBA» B K Y h666
  have h668 : EA Y K B B K E := «lemma:equalanglessymmetric» B K E Y K B h664
  have h669 : EA B K Y B K E := «lemma:equalanglestransitive» B K Y Y K B B K E h667 h668
  have h670 : SS A a K B := («lemma:samesidesymmetric» a A K B h655).1
  have h671 : SS A Y K B := «lemma:sameside2» A a K B K Y h670 h636 h659
  have h672 : SS Y A K B := («lemma:samesidesymmetric» A Y K B h671).1
  obtain ⟨i, h673⟩ := id h604
  have h674 : EA B K E B K i := h673.1
  have h675 : BE B i C := h673.2.2
  have h676 : AO B K E B K C := ⟨B, i, C, h675, h165, h408, h674⟩
  have h677 : EA B K C B K X := «lemma:equalanglessymmetric» B K X B K C h634
  have h678 : AO B K Y B K C := «lemma:angleorderrespectscongruence2» B K E B K C B K Y h676 h669
  have h679 : AO B K Y B K X := «lemma:angleorderrespectscongruence» B K Y B K C B K X h678 h634
  have h680 : SS Y X K B := «lemma:samesidetransitive» Y A K B X h672 h637
  have h681 : AS B K Y Y K X B K X := «lemma:lessanglesum» B K Y X h679 h680
  obtain ⟨p, h682⟩ := id h681
  have h683 : EA Y K X p K X := h682.2.1
  have h684 : EA p K X Y K X := «lemma:equalanglessymmetric» Y K X p K X h683
  have h685 : NC Y K X := «lemma:equalanglesNC» p K X Y K X h684
  have h686 : EA Y K X Y K X := «lemma:equalanglesreflexive» Y K X h685
  have h687 : AS B K E Y K X B K X := «lemma:anglesumrespectscongruence» B K Y Y K X B K X B K E Y K X h681 h669 h686
  have h688 : AS B K E Y K X B K C := «lemma:anglesumcongruence» B K E Y K X B K X B K C h687 h634
  have h689 : EA Y K X E K C := «lemma:anglesubtraction» B K E Y K X B K C E K C h688 h604
  obtain ⟨k, h690⟩ := id h649
  have h691 : EA X K A k K A := h690.2.1
  have h692 : EA k K A X K A := «lemma:equalanglessymmetric» X K A k K A h691
  have h693 : NC X K A := «lemma:equalanglesNC» k K A X K A h692
  have h694 : EA X K A X K A := «lemma:equalanglesreflexive» X K A h693
  have h695 : AS B K C X K A B K A := «lemma:anglesumrespectscongruence» B K X X K A B K A B K C X K A h649 h634 h694
  have h696 : AS B K C X K A B K F := «lemma:anglesumcongruence» B K C X K A B K A B K F h695 h646
  have h697 : EA X K A C K F := «lemma:anglesubtraction» B K C X K A B K F C K F h696 h615
  have h698 : EE P Q K X := «lemma:congruencesymmetric» K X P Q h625
  have h699 : EE P Q K Y := «lemma:congruencesymmetric» K Y P Q h660
  have h700 : EE K X K C := «lemma:congruencetransitive» K X P Q K C h625 h505
  have h701 : EE X A C F := («proposition:04» K X K C A F h700 h40 h697).1
  have h702 : EE K Y K E := «lemma:congruencetransitive» K Y P Q K E h660 h605
  have h703 : EE Y X E C := («proposition:04» K Y K E X C h702 h700 h689).1
  have h704 : EE K B K B := «cn:congruencereflexive» K B
  have h705 : EE B Y B E := («proposition:04» K B K B Y E h704 h702 h669).1
  have h706 : EE A X F C := («lemma:congruenceflip» X A C F h701).1
  have h707 : EE F C E C := «lemma:congruencesymmetric» E C F C h609
  have h708 : EE A X E C := «lemma:congruencetransitive» A X F C E C h706 h707
  have h709 : EE X Y E C := («lemma:congruenceflip» Y X E C h703).2.1
  have h710 : EE E C X Y := «lemma:congruencesymmetric» X Y E C h709
  have h711 : EE A X X Y := «lemma:congruencetransitive» A X E C X Y h708 h710
  have h712 : EE Y B B E := («lemma:congruenceflip» B Y B E h705).2.1
  have h713 : EE B E E C := «lemma:congruencetransitive» B E F C E C h608 h707
  have h714 : EE Y B E C := «lemma:congruencetransitive» Y B B E E C h712 h713
  have h715 : EE E C Y B := «lemma:congruencesymmetric» Y B E C h714
  have h716 : EE X Y Y B := «lemma:congruencetransitive» X Y E C Y B h709 h715
  have h717 : (ON B J) ∧ (ON F J) ∧ (ON G J) ∧ (ON H J) ∧ (EE A B B F) ∧ (EE B F F G) ∧ (EE F G G H) ∧ (EE G H H A) ∧ (EA H A B A B F) ∧ (EA A B F B F G) ∧ (EA B F G F G H) ∧ (EA F G H G H A) ∧ (CR A F B G) ∧ (ON C J) ∧ (ON L J) ∧ (EE A C C L) ∧ (EE C L L A) ∧ (ON E J) ∧ (ON X J) ∧ (ON Y J) ∧ (EE A X X Y) ∧ (EE X Y Y B) ∧ (EE Y B B E) ∧ (EE B E E C) := ⟨h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h326, h392, h436, h437, h575, h626, h661, h711, h716, h712, h713⟩
  exact ⟨B, F, G, H, C, L, E, X, Y, h717⟩

end Euclid
