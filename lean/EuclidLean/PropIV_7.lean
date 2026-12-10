import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_IV_3A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equaltorightisright
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop06
import EuclidLean.Prop11
import EuclidLean.Prop26B
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.7» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) :
    ∃ B C D F G H K, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (TA F G J A) ∧ (TA G H J B) ∧ (TA H K J C) ∧ (TA K F J D) ∧ (BE F A G) ∧ (BE G B H) ∧ (BE H C K) ∧ (BE K D F) ∧ (SQ F G H K) := by
  have h3 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h2
  have h4 : NE A E := «lemma:inequalitysymmetric» E A h3
  have h5 : EE E A P Q := «axiom:circle-center-radius» J E P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» E A P Q h3 h5
  have h7 : E = E := «cn:equalityreflexive» E
  have h8 : (E = E) ∨ (LT E E P Q) := Or.inl h7
  have h9 : IC E J := ⟨E, P, Q, h1, Or.inl h7⟩
  obtain ⟨a, C, h10⟩ := «postulate:line-circle» J E P Q E A h1 h9 h4
  have h11 : BE A E C := h10.2.1
  have h12 : ON C J := h10.2.2.2.1
  obtain ⟨t, h13⟩ := «proposition:11» A E C h11
  have h14 : NC A E t := «lemma:rightangleNC» A E t h13
  have h15 : NE E t := («lemma:NCdistinct» A E t h14).2.1
  have h16 : NE t E := «lemma:inequalitysymmetric» E t h15
  obtain ⟨B, D, h17⟩ := «postulate:line-circle» J E P Q E t h1 h9 h16
  have h18 : CO t E B := h17.1
  have h19 : BE t E D := h17.2.1
  have h20 : ON B J := h17.2.2.1
  have h21 : ON D J := h17.2.2.2.1
  have h22 : BE B E D := h17.2.2.2.2
  have h23 : NE E B := «lemma:centernotoncircle» J E P Q B h1 h20
  have h24 : NE B E := «lemma:inequalitysymmetric» E B h23
  have h25 : RR t E A := «lemma:8.2» A E t h13
  have h26 : RR B E A := «lemma:collinearright» t E A B h25 h18 h24
  have h27 : RR A E B := «lemma:8.2» B E A h26
  have h28 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h29 : NE E C := («lemma:betweennotequal» A E C h11).1
  have h30 : NE C E := «lemma:inequalitysymmetric» E C h29
  have h31 : RR C E B := «lemma:collinearright» A E B C h27 h28 h30
  have h32 : RR B E C := «lemma:8.2» C E B h31
  have h33 : CO B E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
  have h34 : NE E D := («lemma:betweennotequal» B E D h22).1
  have h35 : NE D E := «lemma:inequalitysymmetric» E D h34
  have h36 : RR D E C := «lemma:collinearright» B E C D h32 h33 h35
  have h37 : RR C E D := «lemma:8.2» D E C h36
  have h38 : RR D E A := «lemma:collinearright» B E A D h26 h33 h35
  have h39 : BE C E A := «axiom:betweennesssymmetry» A E C h11
  have h40 : BE D E B := «axiom:betweennesssymmetry» B E D h22
  have h41 : NC A E B := «lemma:rightangleNC» A E B h27
  have h42 : NC B E C := «lemma:rightangleNC» B E C h32
  have h43 : NC C E D := «lemma:rightangleNC» C E D h37
  have h44 : NC D E A := «lemma:rightangleNC» D E A h38
  obtain ⟨G, x, h46⟩ := «lemma:IV.3A» J E P Q A B h1 h2 h20 h41
  have h47 : RR E A G := h46.1
  have h48 : RR E B G := h46.2.1
  have h49 : BE A x B := h46.2.2.1
  have h50 : BE E x G := h46.2.2.2.1
  have h51 : EA A G E B G E := h46.2.2.2.2.1
  have h52 : RR A x E := h46.2.2.2.2.2
  have h53 : NC E A G := «lemma:rightangleNC» E A G h47
  have h54 : NC E G A := («lemma:NCorder» E A G h53).2.2.2.1
  have h55 : TR E G A := h54
  have h56 : NC E B G := «lemma:rightangleNC» E B G h48
  have h57 : NC E G B := («lemma:NCorder» E B G h56).2.2.2.1
  have h58 : TR E G B := h57
  have h59 : EA E G A A G E := «lemma:ABCequalsCBA» E G A h54
  have h60 : EA E G A B G E := «lemma:equalanglestransitive» E G A A G E B G E h59 h51
  have h61 : NC B G E := («lemma:NCorder» E B G h56).2.1
  have h62 : EA B G E E G B := «lemma:ABCequalsCBA» B G E h61
  have h63 : EA E G A E G B := «lemma:equalanglestransitive» E G A B G E E G B h60 h62
  have h64 : RR G A E := «lemma:8.2» E A G h47
  have h65 : RR G B E := «lemma:8.2» E B G h48
  have h66 : EA G A E G B E := «lemma:Euclid4» G A E G B E h64 h65
  have h67 : EE E G E G := «cn:congruencereflexive» E G
  have h68 : (EE G A G B) ∧ (EE E A E B) ∧ (EA G E A G E B) := «proposition:26B» E G A E G B h55 h58 h63 h66 h67
  have h69 : EE G A G B := h68.1
  have h70 : EA G E A G E B := h68.2.2
  have h71 : NE E G := («lemma:NCdistinct» E G B h57).1
  have h72 : (BE E x G) ∨ (x = G) ∨ (BE E G x) := Or.inl h50
  have h73 : RA E G x := «lemma:ray4» E x G (Or.inl h50) h71
  have h74 : NC A E G := («lemma:NCorder» E A G h53).1
  have h75 : EA A E G A E G := «lemma:equalanglesreflexive» A E G h74
  have h76 : A = A := «cn:equalityreflexive» A
  have h77 : (BE E A A) ∨ (A = A) ∨ (BE E A A) := Or.inr (Or.inl h76)
  have h78 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h76)) h3
  have h79 : EA A E G A E x := «lemma:equalangleshelper» A E G A E G A x h75 h78 h73
  have h80 : NC G E B := («lemma:NCorder» E G B h57).1
  have h81 : EA G E B G E B := «lemma:equalanglesreflexive» G E B h80
  have h82 : B = B := «cn:equalityreflexive» B
  have h83 : (BE E B B) ∨ (B = B) ∨ (BE E B B) := Or.inr (Or.inl h82)
  have h84 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h82)) h23
  have h85 : EA G E B x E B := «lemma:equalangleshelper» G E B G E B x B h81 h73 h84
  have h86 : AS A E G G E B A E B := ⟨x, h79, h85, h49⟩
  have h87 : NE G A := («lemma:NCdistinct» E G A h54).2.1
  obtain ⟨p, h88⟩ := «lemma:extension» G A G A h87 h87
  have h89 : BE G A p := h88.1
  have h90 : AS A E G E G A E A p := «proposition:32» E G A p h55 h89
  have h91 : CO G A p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h89))))
  have h92 : NE A p := («lemma:betweennotequal» G A p h89).1
  have h93 : NE p A := «lemma:inequalitysymmetric» A p h92
  have h94 : RR p A E := «lemma:collinearright» G A E p h64 h91 h93
  have h95 : RR E A p := «lemma:8.2» p A E h94
  have h96 : EA A E B E A p := «lemma:Euclid4» A E B E A p h27 h95
  have h97 : AS A E G G E B E A p := «lemma:anglesumcongruence» A E G G E B A E B E A p h86 h96
  have h98 : EA E G A G E B := «lemma:anglesubtraction» A E G E G A E A p G E B h90 h97
  have h99 : EA A E G G E A := «lemma:ABCequalsCBA» A E G h74
  have h100 : EA A E G G E B := «lemma:equalanglestransitive» A E G G E A G E B h99 h70
  have h101 : EA G E B A E G := «lemma:equalanglessymmetric» A E G G E B h100
  have h102 : EA E G A A E G := «lemma:equalanglestransitive» E G A G E B A E G h98 h101
  have h103 : EA A E G E G A := «lemma:equalanglessymmetric» E G A A E G h102
  have h104 : EA A E G A G E := «lemma:equalanglestransitive» A E G E G A A G E h103 h59
  have h105 : TR A E G := h74
  have h106 : EE A E A G := «proposition:06» A E G h105 h104
  have h107 : BE G x E := «axiom:betweennesssymmetry» E x G h50
  have h108 : NE G E := «lemma:inequalitysymmetric» E G h71
  have h109 : (BE G x E) ∨ (x = E) ∨ (BE G E x) := Or.inl h107
  have h110 : RA G E x := «lemma:ray4» G x E (Or.inl h107) h108
  have h111 : NC A G E := («lemma:NCorder» E A G h53).2.1
  have h112 : EA A G E A G E := «lemma:equalanglesreflexive» A G E h111
  have h113 : (BE G A A) ∨ (A = A) ∨ (BE G A A) := Or.inr (Or.inl h76)
  have h114 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl h76)) h87
  have h115 : EA A G E A G x := «lemma:equalangleshelper» A G E A G E A x h112 h114 h110
  have h116 : EA E G B E G B := «lemma:equalanglesreflexive» E G B h57
  have h117 : NE G B := («lemma:NCdistinct» E G B h57).2.1
  have h118 : (BE G B B) ∨ (B = B) ∨ (BE G B B) := Or.inr (Or.inl h82)
  have h119 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl h82)) h117
  have h120 : EA E G B x G B := «lemma:equalangleshelper» E G B E G B x B h116 h110 h119
  have h121 : AS A G E E G B A G B := ⟨x, h115, h120, h49⟩
  have h122 : EA G E B A G E := «lemma:equalanglestransitive» G E B A E G A G E h101 h104
  have h123 : EA G E B B G E := «lemma:equalanglestransitive» G E B A G E B G E h122 h51
  have h124 : EA G E B E G B := «lemma:equalanglestransitive» G E B B G E E G B h123 h62
  have h125 : EA A E B A G B := «lemma:angleaddition» A E G G E B A E B A G E E G B A G B h86 h104 h124 h121
  have h126 : EA A G B A E B := «lemma:equalanglessymmetric» A E B A G B h125
  have h127 : RR A G B := «lemma:equaltorightisright» A E B A G B h27 h126
  have h128 : NE A B := («lemma:NCdistinct» A E B h41).2.2.1
  have h129 : (BE A x B) ∨ (x = B) ∨ (BE A B x) := Or.inl h49
  have h130 : RA A B x := «lemma:ray4» A x B (Or.inl h49) h128
  have h131 : CO E A A := Or.inr (Or.inr (Or.inl h76))
  have h132 : NC E A B := («lemma:NCorder» A E B h41).1
  have h133 : SS B B E A := «lemma:samesidereflexive» E A B h132
  have h134 : SS B x E A := «lemma:sameside2» B B E A A x h133 h131 h130
  have h135 : CO E E A := Or.inl h7
  have h136 : NE E x := («lemma:betweennotequal» E x G h50).2.1
  have h137 : (BE E G x) ∨ (G = x) ∨ (BE E x G) := Or.inr (Or.inr (h50))
  have h138 : RA E x G := «lemma:ray4» E G x (Or.inr (Or.inr (h50))) h136
  have h139 : SS B G E A := «lemma:sameside2» B x E A E G h134 h135 h138
  have h140 : BE B x A := «axiom:betweennesssymmetry» A x B h49
  have h141 : NE B A := «lemma:inequalitysymmetric» A B h128
  have h142 : (BE B x A) ∨ (x = A) ∨ (BE B A x) := Or.inl h140
  have h143 : RA B A x := «lemma:ray4» B x A (Or.inl h140) h141
  have h144 : CO E B B := Or.inr (Or.inr (Or.inl h82))
  have h145 : NC E B A := («lemma:NCorder» A E B h41).2.1
  have h146 : SS A A E B := «lemma:samesidereflexive» E B A h145
  have h147 : SS A x E B := «lemma:sameside2» A A E B B x h146 h144 h143
  have h148 : CO E E B := Or.inl h7
  have h149 : SS A G E B := «lemma:sameside2» A x E B E G h147 h148 h138
  obtain ⟨H, y, h150⟩ := «lemma:IV.3A» J E P Q B C h1 h20 h12 h42
  have h151 : RR E B H := h150.1
  have h152 : RR E C H := h150.2.1
  have h153 : BE B y C := h150.2.2.1
  have h154 : BE E y H := h150.2.2.2.1
  have h155 : EA B H E C H E := h150.2.2.2.2.1
  have h156 : RR B y E := h150.2.2.2.2.2
  have h157 : NC E B H := «lemma:rightangleNC» E B H h151
  have h158 : NC E H B := («lemma:NCorder» E B H h157).2.2.2.1
  have h159 : TR E H B := h158
  have h160 : NC E C H := «lemma:rightangleNC» E C H h152
  have h161 : NC E H C := («lemma:NCorder» E C H h160).2.2.2.1
  have h162 : TR E H C := h161
  have h163 : EA E H B B H E := «lemma:ABCequalsCBA» E H B h158
  have h164 : EA E H B C H E := «lemma:equalanglestransitive» E H B B H E C H E h163 h155
  have h165 : NC C H E := («lemma:NCorder» E C H h160).2.1
  have h166 : EA C H E E H C := «lemma:ABCequalsCBA» C H E h165
  have h167 : EA E H B E H C := «lemma:equalanglestransitive» E H B C H E E H C h164 h166
  have h168 : RR H B E := «lemma:8.2» E B H h151
  have h169 : RR H C E := «lemma:8.2» E C H h152
  have h170 : EA H B E H C E := «lemma:Euclid4» H B E H C E h168 h169
  have h171 : EE E H E H := «cn:congruencereflexive» E H
  have h172 : (EE H B H C) ∧ (EE E B E C) ∧ (EA H E B H E C) := «proposition:26B» E H B E H C h159 h162 h167 h170 h171
  have h173 : EE H B H C := h172.1
  have h174 : EA H E B H E C := h172.2.2
  have h175 : NE E H := («lemma:NCdistinct» E H C h161).1
  have h176 : (BE E y H) ∨ (y = H) ∨ (BE E H y) := Or.inl h154
  have h177 : RA E H y := «lemma:ray4» E y H (Or.inl h154) h175
  have h178 : NC B E H := («lemma:NCorder» E B H h157).1
  have h179 : EA B E H B E H := «lemma:equalanglesreflexive» B E H h178
  have h180 : B = B := «cn:equalityreflexive» B
  have h181 : (BE E B B) ∨ (B = B) ∨ (BE E B B) := h83
  have h182 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h180)) h23
  have h183 : EA B E H B E y := «lemma:equalangleshelper» B E H B E H B y h179 h182 h177
  have h184 : NC H E C := («lemma:NCorder» E H C h161).1
  have h185 : EA H E C H E C := «lemma:equalanglesreflexive» H E C h184
  have h186 : C = C := «cn:equalityreflexive» C
  have h187 : (BE E C C) ∨ (C = C) ∨ (BE E C C) := Or.inr (Or.inl h186)
  have h188 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h186)) h29
  have h189 : EA H E C y E C := «lemma:equalangleshelper» H E C H E C y C h185 h177 h188
  have h190 : AS B E H H E C B E C := ⟨y, h183, h189, h153⟩
  have h191 : NE H B := («lemma:NCdistinct» E H B h158).2.1
  obtain ⟨q, h192⟩ := «lemma:extension» H B H B h191 h191
  have h193 : BE H B q := h192.1
  have h194 : AS B E H E H B E B q := «proposition:32» E H B q h159 h193
  have h195 : CO H B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h193))))
  have h196 : NE B q := («lemma:betweennotequal» H B q h193).1
  have h197 : NE q B := «lemma:inequalitysymmetric» B q h196
  have h198 : RR q B E := «lemma:collinearright» H B E q h168 h195 h197
  have h199 : RR E B q := «lemma:8.2» q B E h198
  have h200 : EA B E C E B q := «lemma:Euclid4» B E C E B q h32 h199
  have h201 : AS B E H H E C E B q := «lemma:anglesumcongruence» B E H H E C B E C E B q h190 h200
  have h202 : EA E H B H E C := «lemma:anglesubtraction» B E H E H B E B q H E C h194 h201
  have h203 : EA B E H H E B := «lemma:ABCequalsCBA» B E H h178
  have h204 : EA B E H H E C := «lemma:equalanglestransitive» B E H H E B H E C h203 h174
  have h205 : EA H E C B E H := «lemma:equalanglessymmetric» B E H H E C h204
  have h206 : EA E H B B E H := «lemma:equalanglestransitive» E H B H E C B E H h202 h205
  have h207 : EA B E H E H B := «lemma:equalanglessymmetric» E H B B E H h206
  have h208 : EA B E H B H E := «lemma:equalanglestransitive» B E H E H B B H E h207 h163
  have h209 : TR B E H := h178
  have h210 : EE B E B H := «proposition:06» B E H h209 h208
  have h211 : BE H y E := «axiom:betweennesssymmetry» E y H h154
  have h212 : NE H E := «lemma:inequalitysymmetric» E H h175
  have h213 : (BE H y E) ∨ (y = E) ∨ (BE H E y) := Or.inl h211
  have h214 : RA H E y := «lemma:ray4» H y E (Or.inl h211) h212
  have h215 : NC B H E := («lemma:NCorder» E B H h157).2.1
  have h216 : EA B H E B H E := «lemma:equalanglesreflexive» B H E h215
  have h217 : (BE H B B) ∨ (B = B) ∨ (BE H B B) := Or.inr (Or.inl h82)
  have h218 : RA H B B := «lemma:ray4» H B B (Or.inr (Or.inl h180)) h191
  have h219 : EA B H E B H y := «lemma:equalangleshelper» B H E B H E B y h216 h218 h214
  have h220 : EA E H C E H C := «lemma:equalanglesreflexive» E H C h161
  have h221 : NE H C := («lemma:NCdistinct» E H C h161).2.1
  have h222 : (BE H C C) ∨ (C = C) ∨ (BE H C C) := Or.inr (Or.inl h186)
  have h223 : RA H C C := «lemma:ray4» H C C (Or.inr (Or.inl h186)) h221
  have h224 : EA E H C y H C := «lemma:equalangleshelper» E H C E H C y C h220 h214 h223
  have h225 : AS B H E E H C B H C := ⟨y, h219, h224, h153⟩
  have h226 : EA H E C B H E := «lemma:equalanglestransitive» H E C B E H B H E h205 h208
  have h227 : EA H E C C H E := «lemma:equalanglestransitive» H E C B H E C H E h226 h155
  have h228 : EA H E C E H C := «lemma:equalanglestransitive» H E C C H E E H C h227 h166
  have h229 : EA B E C B H C := «lemma:angleaddition» B E H H E C B E C B H E E H C B H C h190 h208 h228 h225
  have h230 : EA B H C B E C := «lemma:equalanglessymmetric» B E C B H C h229
  have h231 : RR B H C := «lemma:equaltorightisright» B E C B H C h32 h230
  have h232 : NE B C := («lemma:NCdistinct» B E C h42).2.2.1
  have h233 : (BE B y C) ∨ (y = C) ∨ (BE B C y) := Or.inl h153
  have h234 : RA B C y := «lemma:ray4» B y C (Or.inl h153) h232
  have h235 : CO E B B := Or.inr (Or.inr (Or.inl h180))
  have h236 : NC E B C := («lemma:NCorder» B E C h42).1
  have h237 : SS C C E B := «lemma:samesidereflexive» E B C h236
  have h238 : SS C y E B := «lemma:sameside2» C C E B B y h237 h235 h234
  have h239 : CO E E B := Or.inl h7
  have h240 : NE E y := («lemma:betweennotequal» E y H h154).2.1
  have h241 : (BE E H y) ∨ (H = y) ∨ (BE E y H) := Or.inr (Or.inr (h154))
  have h242 : RA E y H := «lemma:ray4» E H y (Or.inr (Or.inr (h154))) h240
  have h243 : SS C H E B := «lemma:sameside2» C y E B E H h238 h239 h242
  have h244 : BE C y B := «axiom:betweennesssymmetry» B y C h153
  have h245 : NE C B := «lemma:inequalitysymmetric» B C h232
  have h246 : (BE C y B) ∨ (y = B) ∨ (BE C B y) := Or.inl h244
  have h247 : RA C B y := «lemma:ray4» C y B (Or.inl h244) h245
  have h248 : CO E C C := Or.inr (Or.inr (Or.inl h186))
  have h249 : NC E C B := («lemma:NCorder» B E C h42).2.1
  have h250 : SS B B E C := «lemma:samesidereflexive» E C B h249
  have h251 : SS B y E C := «lemma:sameside2» B B E C C y h250 h248 h247
  have h252 : CO E E C := Or.inl h7
  have h253 : SS B H E C := «lemma:sameside2» B y E C E H h251 h252 h242
  obtain ⟨K, z, h254⟩ := «lemma:IV.3A» J E P Q C D h1 h12 h21 h43
  have h255 : RR E C K := h254.1
  have h256 : RR E D K := h254.2.1
  have h257 : BE C z D := h254.2.2.1
  have h258 : BE E z K := h254.2.2.2.1
  have h259 : EA C K E D K E := h254.2.2.2.2.1
  have h260 : RR C z E := h254.2.2.2.2.2
  have h261 : NC E C K := «lemma:rightangleNC» E C K h255
  have h262 : NC E K C := («lemma:NCorder» E C K h261).2.2.2.1
  have h263 : TR E K C := h262
  have h264 : NC E D K := «lemma:rightangleNC» E D K h256
  have h265 : NC E K D := («lemma:NCorder» E D K h264).2.2.2.1
  have h266 : TR E K D := h265
  have h267 : EA E K C C K E := «lemma:ABCequalsCBA» E K C h262
  have h268 : EA E K C D K E := «lemma:equalanglestransitive» E K C C K E D K E h267 h259
  have h269 : NC D K E := («lemma:NCorder» E D K h264).2.1
  have h270 : EA D K E E K D := «lemma:ABCequalsCBA» D K E h269
  have h271 : EA E K C E K D := «lemma:equalanglestransitive» E K C D K E E K D h268 h270
  have h272 : RR K C E := «lemma:8.2» E C K h255
  have h273 : RR K D E := «lemma:8.2» E D K h256
  have h274 : EA K C E K D E := «lemma:Euclid4» K C E K D E h272 h273
  have h275 : EE E K E K := «cn:congruencereflexive» E K
  have h276 : (EE K C K D) ∧ (EE E C E D) ∧ (EA K E C K E D) := «proposition:26B» E K C E K D h263 h266 h271 h274 h275
  have h277 : EE K C K D := h276.1
  have h278 : EA K E C K E D := h276.2.2
  have h279 : NE E K := («lemma:NCdistinct» E K D h265).1
  have h280 : (BE E z K) ∨ (z = K) ∨ (BE E K z) := Or.inl h258
  have h281 : RA E K z := «lemma:ray4» E z K (Or.inl h258) h279
  have h282 : NC C E K := («lemma:NCorder» E C K h261).1
  have h283 : EA C E K C E K := «lemma:equalanglesreflexive» C E K h282
  have h284 : C = C := «cn:equalityreflexive» C
  have h285 : (BE E C C) ∨ (C = C) ∨ (BE E C C) := h187
  have h286 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h284)) h29
  have h287 : EA C E K C E z := «lemma:equalangleshelper» C E K C E K C z h283 h286 h281
  have h288 : NC K E D := («lemma:NCorder» E K D h265).1
  have h289 : EA K E D K E D := «lemma:equalanglesreflexive» K E D h288
  have h290 : D = D := «cn:equalityreflexive» D
  have h291 : (BE E D D) ∨ (D = D) ∨ (BE E D D) := Or.inr (Or.inl h290)
  have h292 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h290)) h34
  have h293 : EA K E D z E D := «lemma:equalangleshelper» K E D K E D z D h289 h281 h292
  have h294 : AS C E K K E D C E D := ⟨z, h287, h293, h257⟩
  have h295 : NE K C := («lemma:NCdistinct» E K C h262).2.1
  obtain ⟨r, h296⟩ := «lemma:extension» K C K C h295 h295
  have h297 : BE K C r := h296.1
  have h298 : AS C E K E K C E C r := «proposition:32» E K C r h263 h297
  have h299 : CO K C r := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h297))))
  have h300 : NE C r := («lemma:betweennotequal» K C r h297).1
  have h301 : NE r C := «lemma:inequalitysymmetric» C r h300
  have h302 : RR r C E := «lemma:collinearright» K C E r h272 h299 h301
  have h303 : RR E C r := «lemma:8.2» r C E h302
  have h304 : EA C E D E C r := «lemma:Euclid4» C E D E C r h37 h303
  have h305 : AS C E K K E D E C r := «lemma:anglesumcongruence» C E K K E D C E D E C r h294 h304
  have h306 : EA E K C K E D := «lemma:anglesubtraction» C E K E K C E C r K E D h298 h305
  have h307 : EA C E K K E C := «lemma:ABCequalsCBA» C E K h282
  have h308 : EA C E K K E D := «lemma:equalanglestransitive» C E K K E C K E D h307 h278
  have h309 : EA K E D C E K := «lemma:equalanglessymmetric» C E K K E D h308
  have h310 : EA E K C C E K := «lemma:equalanglestransitive» E K C K E D C E K h306 h309
  have h311 : EA C E K E K C := «lemma:equalanglessymmetric» E K C C E K h310
  have h312 : EA C E K C K E := «lemma:equalanglestransitive» C E K E K C C K E h311 h267
  have h313 : TR C E K := h282
  have h314 : EE C E C K := «proposition:06» C E K h313 h312
  have h315 : BE K z E := «axiom:betweennesssymmetry» E z K h258
  have h316 : NE K E := «lemma:inequalitysymmetric» E K h279
  have h317 : (BE K z E) ∨ (z = E) ∨ (BE K E z) := Or.inl h315
  have h318 : RA K E z := «lemma:ray4» K z E (Or.inl h315) h316
  have h319 : NC C K E := («lemma:NCorder» E C K h261).2.1
  have h320 : EA C K E C K E := «lemma:equalanglesreflexive» C K E h319
  have h321 : (BE K C C) ∨ (C = C) ∨ (BE K C C) := Or.inr (Or.inl h186)
  have h322 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl h284)) h295
  have h323 : EA C K E C K z := «lemma:equalangleshelper» C K E C K E C z h320 h322 h318
  have h324 : EA E K D E K D := «lemma:equalanglesreflexive» E K D h265
  have h325 : NE K D := («lemma:NCdistinct» E K D h265).2.1
  have h326 : (BE K D D) ∨ (D = D) ∨ (BE K D D) := Or.inr (Or.inl h290)
  have h327 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl h290)) h325
  have h328 : EA E K D z K D := «lemma:equalangleshelper» E K D E K D z D h324 h318 h327
  have h329 : AS C K E E K D C K D := ⟨z, h323, h328, h257⟩
  have h330 : EA K E D C K E := «lemma:equalanglestransitive» K E D C E K C K E h309 h312
  have h331 : EA K E D D K E := «lemma:equalanglestransitive» K E D C K E D K E h330 h259
  have h332 : EA K E D E K D := «lemma:equalanglestransitive» K E D D K E E K D h331 h270
  have h333 : EA C E D C K D := «lemma:angleaddition» C E K K E D C E D C K E E K D C K D h294 h312 h332 h329
  have h334 : EA C K D C E D := «lemma:equalanglessymmetric» C E D C K D h333
  have h335 : RR C K D := «lemma:equaltorightisright» C E D C K D h37 h334
  have h336 : NE C D := («lemma:NCdistinct» C E D h43).2.2.1
  have h337 : (BE C z D) ∨ (z = D) ∨ (BE C D z) := Or.inl h257
  have h338 : RA C D z := «lemma:ray4» C z D (Or.inl h257) h336
  have h339 : CO E C C := Or.inr (Or.inr (Or.inl h284))
  have h340 : NC E C D := («lemma:NCorder» C E D h43).1
  have h341 : SS D D E C := «lemma:samesidereflexive» E C D h340
  have h342 : SS D z E C := «lemma:sameside2» D D E C C z h341 h339 h338
  have h343 : CO E E C := Or.inl h7
  have h344 : NE E z := («lemma:betweennotequal» E z K h258).2.1
  have h345 : (BE E K z) ∨ (K = z) ∨ (BE E z K) := Or.inr (Or.inr (h258))
  have h346 : RA E z K := «lemma:ray4» E K z (Or.inr (Or.inr (h258))) h344
  have h347 : SS D K E C := «lemma:sameside2» D z E C E K h342 h343 h346
  have h348 : BE D z C := «axiom:betweennesssymmetry» C z D h257
  have h349 : NE D C := «lemma:inequalitysymmetric» C D h336
  have h350 : (BE D z C) ∨ (z = C) ∨ (BE D C z) := Or.inl h348
  have h351 : RA D C z := «lemma:ray4» D z C (Or.inl h348) h349
  have h352 : CO E D D := Or.inr (Or.inr (Or.inl h290))
  have h353 : NC E D C := («lemma:NCorder» C E D h43).2.1
  have h354 : SS C C E D := «lemma:samesidereflexive» E D C h353
  have h355 : SS C z E D := «lemma:sameside2» C C E D D z h354 h352 h351
  have h356 : CO E E D := Or.inl h7
  have h357 : SS C K E D := «lemma:sameside2» C z E D E K h355 h356 h346
  obtain ⟨F, w, h358⟩ := «lemma:IV.3A» J E P Q D A h1 h21 h2 h44
  have h359 : RR E D F := h358.1
  have h360 : RR E A F := h358.2.1
  have h361 : BE D w A := h358.2.2.1
  have h362 : BE E w F := h358.2.2.2.1
  have h363 : EA D F E A F E := h358.2.2.2.2.1
  have h364 : RR D w E := h358.2.2.2.2.2
  have h365 : NC E D F := «lemma:rightangleNC» E D F h359
  have h366 : NC E F D := («lemma:NCorder» E D F h365).2.2.2.1
  have h367 : TR E F D := h366
  have h368 : NC E A F := «lemma:rightangleNC» E A F h360
  have h369 : NC E F A := («lemma:NCorder» E A F h368).2.2.2.1
  have h370 : TR E F A := h369
  have h371 : EA E F D D F E := «lemma:ABCequalsCBA» E F D h366
  have h372 : EA E F D A F E := «lemma:equalanglestransitive» E F D D F E A F E h371 h363
  have h373 : NC A F E := («lemma:NCorder» E A F h368).2.1
  have h374 : EA A F E E F A := «lemma:ABCequalsCBA» A F E h373
  have h375 : EA E F D E F A := «lemma:equalanglestransitive» E F D A F E E F A h372 h374
  have h376 : RR F D E := «lemma:8.2» E D F h359
  have h377 : RR F A E := «lemma:8.2» E A F h360
  have h378 : EA F D E F A E := «lemma:Euclid4» F D E F A E h376 h377
  have h379 : EE E F E F := «cn:congruencereflexive» E F
  have h380 : (EE F D F A) ∧ (EE E D E A) ∧ (EA F E D F E A) := «proposition:26B» E F D E F A h367 h370 h375 h378 h379
  have h381 : EE F D F A := h380.1
  have h382 : EA F E D F E A := h380.2.2
  have h383 : NE E F := («lemma:NCdistinct» E F A h369).1
  have h384 : (BE E w F) ∨ (w = F) ∨ (BE E F w) := Or.inl h362
  have h385 : RA E F w := «lemma:ray4» E w F (Or.inl h362) h383
  have h386 : NC D E F := («lemma:NCorder» E D F h365).1
  have h387 : EA D E F D E F := «lemma:equalanglesreflexive» D E F h386
  have h388 : D = D := «cn:equalityreflexive» D
  have h389 : (BE E D D) ∨ (D = D) ∨ (BE E D D) := h291
  have h390 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h388)) h34
  have h391 : EA D E F D E w := «lemma:equalangleshelper» D E F D E F D w h387 h390 h385
  have h392 : NC F E A := («lemma:NCorder» E F A h369).1
  have h393 : EA F E A F E A := «lemma:equalanglesreflexive» F E A h392
  have h394 : A = A := «cn:equalityreflexive» A
  have h395 : (BE E A A) ∨ (A = A) ∨ (BE E A A) := h77
  have h396 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h394)) h3
  have h397 : EA F E A w E A := «lemma:equalangleshelper» F E A F E A w A h393 h385 h396
  have h398 : AS D E F F E A D E A := ⟨w, h391, h397, h361⟩
  have h399 : NE F D := («lemma:NCdistinct» E F D h366).2.1
  obtain ⟨s, h400⟩ := «lemma:extension» F D F D h399 h399
  have h401 : BE F D s := h400.1
  have h402 : AS D E F E F D E D s := «proposition:32» E F D s h367 h401
  have h403 : CO F D s := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h401))))
  have h404 : NE D s := («lemma:betweennotequal» F D s h401).1
  have h405 : NE s D := «lemma:inequalitysymmetric» D s h404
  have h406 : RR s D E := «lemma:collinearright» F D E s h376 h403 h405
  have h407 : RR E D s := «lemma:8.2» s D E h406
  have h408 : EA D E A E D s := «lemma:Euclid4» D E A E D s h38 h407
  have h409 : AS D E F F E A E D s := «lemma:anglesumcongruence» D E F F E A D E A E D s h398 h408
  have h410 : EA E F D F E A := «lemma:anglesubtraction» D E F E F D E D s F E A h402 h409
  have h411 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h386
  have h412 : EA D E F F E A := «lemma:equalanglestransitive» D E F F E D F E A h411 h382
  have h413 : EA F E A D E F := «lemma:equalanglessymmetric» D E F F E A h412
  have h414 : EA E F D D E F := «lemma:equalanglestransitive» E F D F E A D E F h410 h413
  have h415 : EA D E F E F D := «lemma:equalanglessymmetric» E F D D E F h414
  have h416 : EA D E F D F E := «lemma:equalanglestransitive» D E F E F D D F E h415 h371
  have h417 : TR D E F := h386
  have h418 : EE D E D F := «proposition:06» D E F h417 h416
  have h419 : BE F w E := «axiom:betweennesssymmetry» E w F h362
  have h420 : NE F E := «lemma:inequalitysymmetric» E F h383
  have h421 : (BE F w E) ∨ (w = E) ∨ (BE F E w) := Or.inl h419
  have h422 : RA F E w := «lemma:ray4» F w E (Or.inl h419) h420
  have h423 : NC D F E := («lemma:NCorder» E D F h365).2.1
  have h424 : EA D F E D F E := «lemma:equalanglesreflexive» D F E h423
  have h425 : (BE F D D) ∨ (D = D) ∨ (BE F D D) := Or.inr (Or.inl h290)
  have h426 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl h388)) h399
  have h427 : EA D F E D F w := «lemma:equalangleshelper» D F E D F E D w h424 h426 h422
  have h428 : EA E F A E F A := «lemma:equalanglesreflexive» E F A h369
  have h429 : NE F A := («lemma:NCdistinct» E F A h369).2.1
  have h430 : (BE F A A) ∨ (A = A) ∨ (BE F A A) := Or.inr (Or.inl h76)
  have h431 : RA F A A := «lemma:ray4» F A A (Or.inr (Or.inl h394)) h429
  have h432 : EA E F A w F A := «lemma:equalangleshelper» E F A E F A w A h428 h422 h431
  have h433 : AS D F E E F A D F A := ⟨w, h427, h432, h361⟩
  have h434 : EA F E A D F E := «lemma:equalanglestransitive» F E A D E F D F E h413 h416
  have h435 : EA F E A A F E := «lemma:equalanglestransitive» F E A D F E A F E h434 h363
  have h436 : EA F E A E F A := «lemma:equalanglestransitive» F E A A F E E F A h435 h374
  have h437 : EA D E A D F A := «lemma:angleaddition» D E F F E A D E A D F E E F A D F A h398 h416 h436 h433
  have h438 : EA D F A D E A := «lemma:equalanglessymmetric» D E A D F A h437
  have h439 : RR D F A := «lemma:equaltorightisright» D E A D F A h38 h438
  have h440 : NE D A := («lemma:NCdistinct» D E A h44).2.2.1
  have h441 : (BE D w A) ∨ (w = A) ∨ (BE D A w) := Or.inl h361
  have h442 : RA D A w := «lemma:ray4» D w A (Or.inl h361) h440
  have h443 : CO E D D := Or.inr (Or.inr (Or.inl h388))
  have h444 : NC E D A := («lemma:NCorder» D E A h44).1
  have h445 : SS A A E D := «lemma:samesidereflexive» E D A h444
  have h446 : SS A w E D := «lemma:sameside2» A A E D D w h445 h443 h442
  have h447 : CO E E D := Or.inl h7
  have h448 : NE E w := («lemma:betweennotequal» E w F h362).2.1
  have h449 : (BE E F w) ∨ (F = w) ∨ (BE E w F) := Or.inr (Or.inr (h362))
  have h450 : RA E w F := «lemma:ray4» E F w (Or.inr (Or.inr (h362))) h448
  have h451 : SS A F E D := «lemma:sameside2» A w E D E F h446 h447 h450
  have h452 : BE A w D := «axiom:betweennesssymmetry» D w A h361
  have h453 : NE A D := «lemma:inequalitysymmetric» D A h440
  have h454 : (BE A w D) ∨ (w = D) ∨ (BE A D w) := Or.inl h452
  have h455 : RA A D w := «lemma:ray4» A w D (Or.inl h452) h453
  have h456 : CO E A A := Or.inr (Or.inr (Or.inl h394))
  have h457 : NC E A D := («lemma:NCorder» D E A h44).2.1
  have h458 : SS D D E A := «lemma:samesidereflexive» E A D h457
  have h459 : SS D w E A := «lemma:sameside2» D D E A A w h458 h456 h455
  have h460 : CO E E A := Or.inl h7
  have h461 : SS D F E A := «lemma:sameside2» D w E A E F h459 h460 h450
  have h462 : CO E A E := Or.inr (Or.inl h7)
  have h463 : OS B E A D := ⟨E, h22, h462, h132⟩
  have h464 : SS G B E A := («lemma:samesidesymmetric» B G E A h139).1
  have h465 : OS G E A D := «lemma:planeseparation» G B E A D h464 h463
  have h466 : OS D E A G := «lemma:oppositesidesymmetric» G E A D h465
  have h467 : SS F D E A := («lemma:samesidesymmetric» D F E A h461).1
  have h468 : OS F E A G := «lemma:planeseparation» F D E A G h467 h466
  have h469 : OS G E A F := «lemma:oppositesidesymmetric» F E A G h468
  have h470 : CO A G F := «lemma:erectedperpendicularunique3» E A G F h47 h360
  obtain ⟨c, h471⟩ := id h469
  have h472 : BE G c F := h471.1
  have h473 : CO E A c := h471.2.1
  have h474 : CO G c F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h472))))
  have h475 : CO G F c := («lemma:collinearorder» G c F h474).2.2.2.1
  have h476 : CO G F A := («lemma:collinearorder» A G F h470).2.1
  have h477 : NE G F := («lemma:betweennotequal» G c F h472).2.2
  have h478 : G = G := «cn:equalityreflexive» G
  have h479 : CO G F G := Or.inr (Or.inl h478)
  have h486 : c = A := by
    have hf : (NE c A) → False := by
      intro h480
      have h481 : CO c A G := «lemma:collinear5» G F c A G h477 h475 h476 h479
      have h482 : CO c A E := («lemma:collinearorder» E A c h473).2.2.2.2
      have h483 : CO A G E := «lemma:collinear4» c A G E h481 h482 h480
      have h484 : CO E A G := («lemma:collinearorder» A G E h483).2.2.1
      have h485 : NC E A G := h53
      exact nc_co_false h485 h484
    exact Classical.byContradiction hf
  have h487 : BE G A F := by subst h486; exact h472
  have h488 : CO E B E := Or.inr (Or.inl h7)
  have h489 : OS A E B C := ⟨E, h11, h488, h145⟩
  have h490 : SS G A E B := («lemma:samesidesymmetric» A G E B h149).1
  have h491 : OS G E B C := «lemma:planeseparation» G A E B C h490 h489
  have h492 : OS C E B G := «lemma:oppositesidesymmetric» G E B C h491
  have h493 : SS H C E B := («lemma:samesidesymmetric» C H E B h243).1
  have h494 : OS H E B G := «lemma:planeseparation» H C E B G h493 h492
  have h495 : OS G E B H := «lemma:oppositesidesymmetric» H E B G h494
  have h496 : CO B G H := «lemma:erectedperpendicularunique3» E B G H h48 h151
  obtain ⟨d, h497⟩ := id h495
  have h498 : BE G d H := h497.1
  have h499 : CO E B d := h497.2.1
  have h500 : CO G d H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h498))))
  have h501 : CO G H d := («lemma:collinearorder» G d H h500).2.2.2.1
  have h502 : CO G H B := («lemma:collinearorder» B G H h496).2.1
  have h503 : NE G H := («lemma:betweennotequal» G d H h498).2.2
  have h504 : G = G := «cn:equalityreflexive» G
  have h505 : CO G H G := Or.inr (Or.inl h504)
  have h512 : d = B := by
    have hf : (NE d B) → False := by
      intro h506
      have h507 : CO d B G := «lemma:collinear5» G H d B G h503 h501 h502 h505
      have h508 : CO d B E := («lemma:collinearorder» E B d h499).2.2.2.2
      have h509 : CO B G E := «lemma:collinear4» d B G E h507 h508 h506
      have h510 : CO E B G := («lemma:collinearorder» B G E h509).2.2.1
      have h511 : NC E B G := h56
      exact nc_co_false h511 h510
    exact Classical.byContradiction hf
  have h513 : BE G B H := by subst h512; exact h498
  have h514 : CO E C E := Or.inr (Or.inl h7)
  have h515 : OS B E C D := ⟨E, h22, h514, h249⟩
  have h516 : SS H B E C := («lemma:samesidesymmetric» B H E C h253).1
  have h517 : OS H E C D := «lemma:planeseparation» H B E C D h516 h515
  have h518 : OS D E C H := «lemma:oppositesidesymmetric» H E C D h517
  have h519 : SS K D E C := («lemma:samesidesymmetric» D K E C h347).1
  have h520 : OS K E C H := «lemma:planeseparation» K D E C H h519 h518
  have h521 : OS H E C K := «lemma:oppositesidesymmetric» K E C H h520
  have h522 : CO C H K := «lemma:erectedperpendicularunique3» E C H K h152 h255
  obtain ⟨e, h523⟩ := id h521
  have h524 : BE H e K := h523.1
  have h525 : CO E C e := h523.2.1
  have h526 : CO H e K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h524))))
  have h527 : CO H K e := («lemma:collinearorder» H e K h526).2.2.2.1
  have h528 : CO H K C := («lemma:collinearorder» C H K h522).2.1
  have h529 : NE H K := («lemma:betweennotequal» H e K h524).2.2
  have h530 : H = H := «cn:equalityreflexive» H
  have h531 : CO H K H := Or.inr (Or.inl h530)
  have h538 : e = C := by
    have hf : (NE e C) → False := by
      intro h532
      have h533 : CO e C H := «lemma:collinear5» H K e C H h529 h527 h528 h531
      have h534 : CO e C E := («lemma:collinearorder» E C e h525).2.2.2.2
      have h535 : CO C H E := «lemma:collinear4» e C H E h533 h534 h532
      have h536 : CO E C H := («lemma:collinearorder» C H E h535).2.2.1
      have h537 : NC E C H := h160
      exact nc_co_false h537 h536
    exact Classical.byContradiction hf
  have h539 : BE H C K := by subst h538; exact h524
  have h540 : CO E D E := Or.inr (Or.inl h7)
  have h541 : OS C E D A := ⟨E, h39, h540, h353⟩
  have h542 : SS K C E D := («lemma:samesidesymmetric» C K E D h357).1
  have h543 : OS K E D A := «lemma:planeseparation» K C E D A h542 h541
  have h544 : OS A E D K := «lemma:oppositesidesymmetric» K E D A h543
  have h545 : SS F A E D := («lemma:samesidesymmetric» A F E D h451).1
  have h546 : OS F E D K := «lemma:planeseparation» F A E D K h545 h544
  have h547 : OS K E D F := «lemma:oppositesidesymmetric» F E D K h546
  have h548 : CO D K F := «lemma:erectedperpendicularunique3» E D K F h256 h359
  obtain ⟨f, h549⟩ := id h547
  have h550 : BE K f F := h549.1
  have h551 : CO E D f := h549.2.1
  have h552 : CO K f F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h550))))
  have h553 : CO K F f := («lemma:collinearorder» K f F h552).2.2.2.1
  have h554 : CO K F D := («lemma:collinearorder» D K F h548).2.1
  have h555 : NE K F := («lemma:betweennotequal» K f F h550).2.2
  have h556 : K = K := «cn:equalityreflexive» K
  have h557 : CO K F K := Or.inr (Or.inl h556)
  have h564 : f = D := by
    have hf : (NE f D) → False := by
      intro h558
      have h559 : CO f D K := «lemma:collinear5» K F f D K h555 h553 h554 h557
      have h560 : CO f D E := («lemma:collinearorder» E D f h551).2.2.2.2
      have h561 : CO D K E := «lemma:collinear4» f D K E h559 h560 h558
      have h562 : CO E D K := («lemma:collinearorder» D K E h561).2.2.1
      have h563 : NC E D K := h264
      exact nc_co_false h563 h562
    exact Classical.byContradiction hf
  have h565 : BE K D F := by subst h564; exact h550
  have h566 : BE F A G := «axiom:betweennesssymmetry» G A F h487
  have h567 : EE A G A E := «lemma:congruencesymmetric» A E A G h106
  have h568 : EE A G E A := («lemma:congruenceflip» A G A E h567).2.2
  have h569 : EE G B G A := «lemma:congruencesymmetric» G A G B h69
  have h570 : EE G B A G := («lemma:congruenceflip» G B G A h569).2.2
  have h571 : EE G B E A := «lemma:congruencetransitive» G B A G E A h570 h568
  have h572 : EE B H B E := «lemma:congruencesymmetric» B E B H h210
  have h573 : EE B H E B := («lemma:congruenceflip» B H B E h572).2.2
  have h574 : EE E B E A := «lemma:radiiequal» J E P Q B A h1 h20 h2
  have h575 : EE B H E A := «lemma:congruencetransitive» B H E B E A h573 h574
  have h576 : EE H C H B := «lemma:congruencesymmetric» H B H C h173
  have h577 : EE H C B H := («lemma:congruenceflip» H C H B h576).2.2
  have h578 : EE H C E A := «lemma:congruencetransitive» H C B H E A h577 h575
  have h579 : EE C K C E := «lemma:congruencesymmetric» C E C K h314
  have h580 : EE C K E C := («lemma:congruenceflip» C K C E h579).2.2
  have h581 : EE E C E A := «lemma:radiiequal» J E P Q C A h1 h12 h2
  have h582 : EE C K E A := «lemma:congruencetransitive» C K E C E A h580 h581
  have h583 : EE K D K C := «lemma:congruencesymmetric» K C K D h277
  have h584 : EE K D C K := («lemma:congruenceflip» K D K C h583).2.2
  have h585 : EE K D E A := «lemma:congruencetransitive» K D C K E A h584 h582
  have h586 : EE D F D E := «lemma:congruencesymmetric» D E D F h418
  have h587 : EE D F E D := («lemma:congruenceflip» D F D E h586).2.2
  have h588 : EE E D E A := «lemma:radiiequal» J E P Q D A h1 h21 h2
  have h589 : EE D F E A := «lemma:congruencetransitive» D F E D E A h587 h588
  have h590 : EE F A F D := «lemma:congruencesymmetric» F D F A h381
  have h591 : EE F A D F := («lemma:congruenceflip» F A F D h590).2.2
  have h592 : EE F A E A := «lemma:congruencetransitive» F A D F E A h591 h589
  have h593 : EE E A G B := «lemma:congruencesymmetric» G B E A h571
  have h594 : EE F A G B := «lemma:congruencetransitive» F A E A G B h592 h593
  have h595 : EE E A B H := «lemma:congruencesymmetric» B H E A h575
  have h596 : EE A G B H := «lemma:congruencetransitive» A G E A B H h568 h595
  have h597 : EE F G G H := «cn:sumofparts» F A G B G H h594 h596 h566 h513
  have h598 : EE E A H C := «lemma:congruencesymmetric» H C E A h578
  have h599 : EE F A H C := «lemma:congruencetransitive» F A E A H C h592 h598
  have h600 : EE E A C K := «lemma:congruencesymmetric» C K E A h582
  have h601 : EE A G C K := «lemma:congruencetransitive» A G E A C K h568 h600
  have h602 : EE F G H K := «cn:sumofparts» F A H C G K h599 h601 h566 h539
  have h603 : EE E A K D := «lemma:congruencesymmetric» K D E A h585
  have h604 : EE F A K D := «lemma:congruencetransitive» F A E A K D h592 h603
  have h605 : EE E A D F := «lemma:congruencesymmetric» D F E A h589
  have h606 : EE A G D F := «lemma:congruencetransitive» A G E A D F h568 h605
  have h607 : EE F G K F := «cn:sumofparts» F A K D G F h604 h606 h566 h565
  have h608 : BE G A F := «axiom:betweennesssymmetry» F A G h566
  have h609 : (BE G H B) ∨ (H = B) ∨ (BE G B H) := Or.inr (Or.inr (h513))
  have h610 : RA G B H := «lemma:ray4» G H B (Or.inr (Or.inr (h513))) h117
  have h611 : RR A G H := «lemma:8.3» A G B H h127 h610
  have h612 : RR H G A := «lemma:8.2» A G H h611
  have h613 : (BE G F A) ∨ (F = A) ∨ (BE G A F) := Or.inr (Or.inr (h487))
  have h614 : RA G A F := «lemma:ray4» G F A (Or.inr (Or.inr (h608))) h87
  have h615 : RR H G F := «lemma:8.3» H G A F h612 h614
  have h616 : RR F G H := «lemma:8.2» H G F h615
  have h617 : BE H B G := «axiom:betweennesssymmetry» G B H h513
  have h618 : (BE H K C) ∨ (K = C) ∨ (BE H C K) := Or.inr (Or.inr (h539))
  have h619 : RA H C K := «lemma:ray4» H K C (Or.inr (Or.inr (h539))) h221
  have h620 : RR B H K := «lemma:8.3» B H C K h231 h619
  have h621 : RR K H B := «lemma:8.2» B H K h620
  have h622 : (BE H G B) ∨ (G = B) ∨ (BE H B G) := Or.inr (Or.inr (h617))
  have h623 : RA H B G := «lemma:ray4» H G B (Or.inr (Or.inr (h617))) h191
  have h624 : RR K H G := «lemma:8.3» K H B G h621 h623
  have h625 : RR G H K := «lemma:8.2» K H G h624
  have h626 : BE K C H := «axiom:betweennesssymmetry» H C K h539
  have h627 : (BE K F D) ∨ (F = D) ∨ (BE K D F) := Or.inr (Or.inr (h565))
  have h628 : RA K D F := «lemma:ray4» K F D (Or.inr (Or.inr (h565))) h325
  have h629 : RR C K F := «lemma:8.3» C K D F h335 h628
  have h630 : RR F K C := «lemma:8.2» C K F h629
  have h631 : (BE K H C) ∨ (H = C) ∨ (BE K C H) := Or.inr (Or.inr (h626))
  have h632 : RA K C H := «lemma:ray4» K H C (Or.inr (Or.inr (h626))) h295
  have h633 : RR F K H := «lemma:8.3» F K C H h630 h632
  have h634 : RR H K F := «lemma:8.2» F K H h633
  have h635 : BE F D K := «axiom:betweennesssymmetry» K D F h565
  have h636 : (BE F G A) ∨ (G = A) ∨ (BE F A G) := Or.inr (Or.inr (h566))
  have h637 : RA F A G := «lemma:ray4» F G A (Or.inr (Or.inr (h566))) h429
  have h638 : RR D F G := «lemma:8.3» D F A G h439 h637
  have h639 : RR G F D := «lemma:8.2» D F G h638
  have h640 : (BE F K D) ∨ (K = D) ∨ (BE F D K) := Or.inr (Or.inr (h635))
  have h641 : RA F D K := «lemma:ray4» F K D (Or.inr (Or.inr (h635))) h399
  have h642 : RR G F K := «lemma:8.3» G F D K h639 h641
  have h643 : RR K F G := «lemma:8.2» G F K h642
  have h644 : SQ F G H K := ⟨h602, h597, h607, h643, h616, h625, h634⟩
  have h645 : RR F A E := «lemma:8.2» E A F h360
  have h646 : TA F G J A := «lemma:III.16C» J E P Q A F G h1 h2 h566 h645
  have h647 : RR G B E := «lemma:8.2» E B G h48
  have h648 : TA G H J B := «lemma:III.16C» J E P Q B G H h1 h20 h513 h647
  have h649 : RR H C E := «lemma:8.2» E C H h152
  have h650 : TA H K J C := «lemma:III.16C» J E P Q C H K h1 h12 h539 h649
  have h651 : RR K D E := «lemma:8.2» E D K h256
  have h652 : TA K F J D := «lemma:III.16C» J E P Q D K F h1 h21 h565 h651
  have h653 : (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (TA F G J A) ∧ (TA G H J B) ∧ (TA H K J C) ∧ (TA K F J D) ∧ (BE F A G) ∧ (BE G B H) ∧ (BE H C K) ∧ (BE K D F) ∧ (SQ F G H K) := ⟨h20, h12, h21, h646, h648, h650, h652, h566, h513, h539, h565, h644⟩
  exact ⟨B, C, D, F, G, H, K, h653⟩

end Euclid
