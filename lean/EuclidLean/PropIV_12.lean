import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_IV_12A
import EuclidLean.L_IV_3A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_hypotenuseleg
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop08
import EuclidLean.Prop26A
import EuclidLean.Prop26B
import EuclidLean.PropIV_11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.12» (J K P Q A : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) :
    ∃ B C D E G H L M N, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (TA N G J A) ∧ (TA G H J B) ∧ (TA H L J C) ∧ (TA L M J D) ∧ (TA M N J E) ∧ (BE N A G) ∧ (BE G B H) ∧ (BE H C L) ∧ (BE L D M) ∧ (BE M E N) ∧ (EE N G G H) ∧ (EE G H H L) ∧ (EE H L L M) ∧ (EE L M M N) ∧ (EA N G H G H L) ∧ (EA G H L H L M) ∧ (EA H L M L M N) ∧ (EA L M N M N G) := by
  obtain ⟨B, C, D, E, h3⟩ := «proposition:IV.11» J K P Q A h1 h2
  have h4 : ON B J := h3.1
  have h5 : ON C J := h3.2.1
  have h6 : ON D J := h3.2.2.1
  have h7 : ON E J := h3.2.2.2.1
  have h8 : EE A B B C := h3.2.2.2.2.1
  have h9 : EE B C C D := h3.2.2.2.2.2.1
  have h10 : EE C D D E := h3.2.2.2.2.2.2.1
  have h11 : EE D E E A := h3.2.2.2.2.2.2.2.1
  have h12 : EA E A B A B C := h3.2.2.2.2.2.2.2.2.1
  have h13 : EA A B C B C D := h3.2.2.2.2.2.2.2.2.2.1
  have h14 : EA B C D C D E := h3.2.2.2.2.2.2.2.2.2.2.1
  have h15 : EA C D E D E A := h3.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : NC A B C := «lemma:equalanglesNC» E A B A B C h12
  have h17 : NC B C D := «lemma:equalanglesNC» A B C B C D h13
  have h18 : NC C D E := «lemma:equalanglesNC» B C D C D E h14
  have h19 : NC D E A := «lemma:equalanglesNC» C D E D E A h15
  have h20 : EA A B C E A B := «lemma:equalanglessymmetric» E A B A B C h12
  have h21 : NC E A B := «lemma:equalanglesNC» A B C E A B h20
  have h22 : EE A B C D := «lemma:congruencetransitive» A B B C C D h8 h9
  have h23 : EE A B D E := «lemma:congruencetransitive» A B C D D E h22 h10
  have h24 : EE A B E A := «lemma:congruencetransitive» A B D E E A h23 h11
  have h25 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h26 : NE K A := «lemma:centernotoncircle» J K P Q A h1 h2
  have h27 : NE P Q := «axiom:nocollapse» K A P Q h26 h25
  have h28 : K = K := «cn:equalityreflexive» K
  have h29 : EE B C A B := «lemma:congruencesymmetric» A B B C h8
  have h30 : EE C D A B := «lemma:congruencesymmetric» A B C D h22
  have h31 : EE D E A B := «lemma:congruencesymmetric» A B D E h23
  have h32 : EE E A A B := «lemma:congruencesymmetric» A B E A h24
  have h33 : EE A B A B := «cn:congruencereflexive» A B
  have h34 : EE E A A B := h32
  have h35 : EE A E A B := («lemma:congruenceflip» E A A B h34).2.1
  have h36 : EE K A P Q := «axiom:circle-center-radius» J K P Q A h1 h2
  have h37 : (OS E K A B) ∧ (NC E K A) := «lemma:IV.12A» J K P Q E A B h1 h7 h2 h4 h35 h21
  have h38 : OS E K A B := h37.1
  have h39 : NC E K A := h37.2
  have h40 : EE A B B C := h3.2.2.2.2.1
  have h41 : EE B A B C := («lemma:congruenceflip» A B B C h40).2.1
  have h42 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h4
  have h43 : (OS A K B C) ∧ (NC A K B) := «lemma:IV.12A» J K P Q A B C h1 h2 h4 h5 h41 h16
  have h44 : OS A K B C := h43.1
  have h45 : NC A K B := h43.2
  have h46 : EE B C A B := h29
  have h47 : EE A B C D := h22
  have h48 : EE C B C D := («lemma:congruenceflip» B C C D h9).2.1
  have h49 : EE K C P Q := «axiom:circle-center-radius» J K P Q C h1 h5
  have h50 : (OS B K C D) ∧ (NC B K C) := «lemma:IV.12A» J K P Q B C D h1 h4 h5 h6 h48 h17
  have h51 : OS B K C D := h50.1
  have h52 : NC B K C := h50.2
  have h53 : EE C D A B := h30
  have h54 : EE A B D E := h23
  have h55 : EE D C D E := («lemma:congruenceflip» C D D E h10).2.1
  have h56 : EE K D P Q := «axiom:circle-center-radius» J K P Q D h1 h6
  have h57 : (OS C K D E) ∧ (NC C K D) := «lemma:IV.12A» J K P Q C D E h1 h5 h6 h7 h55 h18
  have h58 : OS C K D E := h57.1
  have h59 : NC C K D := h57.2
  have h60 : EE D E A B := h31
  have h61 : EE A B E A := h24
  have h62 : EE E D E A := («lemma:congruenceflip» D E E A h11).2.1
  have h63 : EE K E P Q := «axiom:circle-center-radius» J K P Q E h1 h7
  have h64 : (OS D K E A) ∧ (NC D K E) := «lemma:IV.12A» J K P Q D E A h1 h6 h7 h2 h62 h19
  have h65 : OS D K E A := h64.1
  have h66 : NC D K E := h64.2
  obtain ⟨G, a, h67⟩ := «lemma:IV.3A» J K P Q A B h1 h2 h4 h45
  have h68 : RR K A G := h67.1
  have h69 : RR K B G := h67.2.1
  have h70 : BE A a B := h67.2.2.1
  have h71 : BE K a G := h67.2.2.2.1
  have h72 : EA A G K B G K := h67.2.2.2.2.1
  have h73 : RR A a K := h67.2.2.2.2.2
  obtain ⟨H, b, h74⟩ := «lemma:IV.3A» J K P Q B C h1 h4 h5 h52
  have h75 : RR K B H := h74.1
  have h76 : RR K C H := h74.2.1
  have h77 : BE B b C := h74.2.2.1
  have h78 : BE K b H := h74.2.2.2.1
  have h79 : EA B H K C H K := h74.2.2.2.2.1
  have h80 : RR B b K := h74.2.2.2.2.2
  obtain ⟨L, c, h81⟩ := «lemma:IV.3A» J K P Q C D h1 h5 h6 h59
  have h82 : RR K C L := h81.1
  have h83 : RR K D L := h81.2.1
  have h84 : BE C c D := h81.2.2.1
  have h85 : BE K c L := h81.2.2.2.1
  have h86 : EA C L K D L K := h81.2.2.2.2.1
  have h87 : RR C c K := h81.2.2.2.2.2
  obtain ⟨M, d, h88⟩ := «lemma:IV.3A» J K P Q D E h1 h6 h7 h66
  have h89 : RR K D M := h88.1
  have h90 : RR K E M := h88.2.1
  have h91 : BE D d E := h88.2.2.1
  have h92 : BE K d M := h88.2.2.2.1
  have h93 : EA D M K E M K := h88.2.2.2.2.1
  have h94 : RR D d K := h88.2.2.2.2.2
  obtain ⟨N, e, h95⟩ := «lemma:IV.3A» J K P Q E A h1 h7 h2 h39
  have h96 : RR K E N := h95.1
  have h97 : RR K A N := h95.2.1
  have h98 : BE E e A := h95.2.2.1
  have h99 : BE K e N := h95.2.2.2.1
  have h100 : EA E N K A N K := h95.2.2.2.2.1
  have h101 : RR E e K := h95.2.2.2.2.2
  have h102 : NC K A B := («lemma:NCorder» A K B h45).1
  have h103 : NC K A E := («lemma:NCorder» E K A h39).2.1
  have h104 : OS B K A E := «lemma:oppositesidesymmetric» E K A B h38
  have h105 : NE A B := («lemma:NCdistinct» A B C h16).1
  have h106 : NE A E := («lemma:NCdistinct» K A E h103).2.1
  have h107 : CO A G N := «lemma:erectedperpendicularunique3» K A G N h68 h97
  have h108 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h109 : NE K e := («lemma:betweennotequal» K e N h99).2.1
  have h110 : A = A := «cn:equalityreflexive» A
  have h111 : CO K A A := Or.inr (Or.inr (Or.inl h110))
  have h112 : CO K K A := Or.inl h28
  have h113 : NC K A G := «lemma:rightangleNC» K A G h68
  have h114 : SS B B K A := «lemma:samesidereflexive» K A B h102
  have h115 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := Or.inl h70
  have h116 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h105
  have h117 : SS B a K A := «lemma:sameside2» B B K A A a h114 h111 h116
  have h118 : (BE K a G) ∨ (a = G) ∨ (BE K G a) := Or.inl h71
  have h119 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h108
  have h120 : SS B G K A := «lemma:sameside2» B a K A K G h117 h112 h119
  have h121 : BE A e E := «axiom:betweennesssymmetry» E e A h98
  have h122 : (BE A e E) ∨ (e = E) ∨ (BE A E e) := Or.inl h121
  have h123 : RA A E e := «lemma:ray4» A e E (Or.inl h121) h106
  have h124 : SS E E K A := «lemma:samesidereflexive» K A E h103
  have h125 : SS E e K A := «lemma:sameside2» E E K A A e h124 h111 h123
  have h126 : (BE K e N) ∨ (e = N) ∨ (BE K N e) := Or.inl h99
  have h127 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr (h99))) h109
  have h128 : SS E N K A := «lemma:sameside2» E e K A K N h125 h112 h127
  have h129 : SS G B K A := («lemma:samesidesymmetric» B G K A h120).1
  have h130 : OS G K A E := «lemma:planeseparation» G B K A E h129 h104
  have h131 : OS E K A G := «lemma:oppositesidesymmetric» G K A E h130
  have h132 : SS N E K A := («lemma:samesidesymmetric» E N K A h128).1
  have h133 : OS N K A G := «lemma:planeseparation» N E K A G h132 h131
  have h134 : OS G K A N := «lemma:oppositesidesymmetric» N K A G h133
  obtain ⟨f, h135⟩ := id h134
  have h136 : BE G f N := h135.1
  have h137 : CO K A f := h135.2.1
  have h138 : CO G f N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h136))))
  have h139 : CO G N f := («lemma:collinearorder» G f N h138).2.2.2.1
  have h140 : CO G N A := («lemma:collinearorder» A G N h107).2.1
  have h141 : NE G N := («lemma:betweennotequal» G f N h136).2.2
  have h142 : G = G := «cn:equalityreflexive» G
  have h143 : CO G N G := Or.inr (Or.inl h142)
  have h150 : f = A := by
    have hf : (NE f A) → False := by
      intro h144
      have h145 : CO f A G := «lemma:collinear5» G N f A G h141 h139 h140 h143
      have h146 : CO f A K := («lemma:collinearorder» K A f h137).2.2.2.2
      have h147 : CO A G K := «lemma:collinear4» f A G K h145 h146 h144
      have h148 : CO K A G := («lemma:collinearorder» A G K h147).2.2.1
      have h149 : NC K A G := h113
      exact nc_co_false h149 h148
    exact Classical.byContradiction hf
  have h151 : BE G A N := by subst h150; exact h136
  have h152 : RR N A K := «lemma:8.2» K A N h97
  have h153 : BE N A G := «axiom:betweennesssymmetry» G A N h151
  have h154 : TA N G J A := «lemma:III.16C» J K P Q A N G h1 h2 h153 h152
  have h155 : NC K B C := («lemma:NCorder» B K C h52).1
  have h156 : NC K B A := («lemma:NCorder» A K B h45).2.1
  have h157 : OS C K B A := «lemma:oppositesidesymmetric» A K B C h44
  have h158 : NE B C := («lemma:NCdistinct» B C D h17).1
  have h159 : NE B A := («lemma:NCdistinct» K B A h156).2.1
  have h160 : CO B H G := «lemma:erectedperpendicularunique3» K B H G h75 h69
  have h161 : NE K b := («lemma:betweennotequal» K b H h78).2.1
  have h162 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h163 : B = B := «cn:equalityreflexive» B
  have h164 : CO K B B := Or.inr (Or.inr (Or.inl h163))
  have h165 : CO K K B := Or.inl h28
  have h166 : NC K B H := «lemma:rightangleNC» K B H h75
  have h167 : SS C C K B := «lemma:samesidereflexive» K B C h155
  have h168 : (BE B b C) ∨ (b = C) ∨ (BE B C b) := Or.inl h77
  have h169 : RA B C b := «lemma:ray4» B b C (Or.inl h77) h158
  have h170 : SS C b K B := «lemma:sameside2» C C K B B b h167 h164 h169
  have h171 : (BE K b H) ∨ (b = H) ∨ (BE K H b) := Or.inl h78
  have h172 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr (h78))) h161
  have h173 : SS C H K B := «lemma:sameside2» C b K B K H h170 h165 h172
  have h174 : BE B a A := «axiom:betweennesssymmetry» A a B h70
  have h175 : (BE B a A) ∨ (a = A) ∨ (BE B A a) := Or.inl h174
  have h176 : RA B A a := «lemma:ray4» B a A (Or.inl h174) h159
  have h177 : SS A A K B := «lemma:samesidereflexive» K B A h156
  have h178 : SS A a K B := «lemma:sameside2» A A K B B a h177 h164 h176
  have h179 : (BE K a G) ∨ (a = G) ∨ (BE K G a) := h118
  have h180 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h162
  have h181 : SS A G K B := «lemma:sameside2» A a K B K G h178 h165 h180
  have h182 : SS H C K B := («lemma:samesidesymmetric» C H K B h173).1
  have h183 : OS H K B A := «lemma:planeseparation» H C K B A h182 h157
  have h184 : OS A K B H := «lemma:oppositesidesymmetric» H K B A h183
  have h185 : SS G A K B := («lemma:samesidesymmetric» A G K B h181).1
  have h186 : OS G K B H := «lemma:planeseparation» G A K B H h185 h184
  have h187 : OS H K B G := «lemma:oppositesidesymmetric» G K B H h186
  obtain ⟨g, h188⟩ := id h187
  have h189 : BE H g G := h188.1
  have h190 : CO K B g := h188.2.1
  have h191 : CO H g G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h189))))
  have h192 : CO H G g := («lemma:collinearorder» H g G h191).2.2.2.1
  have h193 : CO H G B := («lemma:collinearorder» B H G h160).2.1
  have h194 : NE H G := («lemma:betweennotequal» H g G h189).2.2
  have h195 : H = H := «cn:equalityreflexive» H
  have h196 : CO H G H := Or.inr (Or.inl h195)
  have h203 : g = B := by
    have hf : (NE g B) → False := by
      intro h197
      have h198 : CO g B H := «lemma:collinear5» H G g B H h194 h192 h193 h196
      have h199 : CO g B K := («lemma:collinearorder» K B g h190).2.2.2.2
      have h200 : CO B H K := «lemma:collinear4» g B H K h198 h199 h197
      have h201 : CO K B H := («lemma:collinearorder» B H K h200).2.2.1
      have h202 : NC K B H := h166
      exact nc_co_false h202 h201
    exact Classical.byContradiction hf
  have h204 : BE H B G := by subst h203; exact h189
  have h205 : RR G B K := «lemma:8.2» K B G h69
  have h206 : BE G B H := «axiom:betweennesssymmetry» H B G h204
  have h207 : TA G H J B := «lemma:III.16C» J K P Q B G H h1 h4 h206 h205
  have h208 : NC K C D := («lemma:NCorder» C K D h59).1
  have h209 : NC K C B := («lemma:NCorder» B K C h52).2.1
  have h210 : OS D K C B := «lemma:oppositesidesymmetric» B K C D h51
  have h211 : NE C D := («lemma:NCdistinct» C D E h18).1
  have h212 : NE C B := («lemma:NCdistinct» K C B h209).2.1
  have h213 : CO C L H := «lemma:erectedperpendicularunique3» K C L H h82 h76
  have h214 : NE K c := («lemma:betweennotequal» K c L h85).2.1
  have h215 : NE K b := («lemma:betweennotequal» K b H h78).2.1
  have h216 : C = C := «cn:equalityreflexive» C
  have h217 : CO K C C := Or.inr (Or.inr (Or.inl h216))
  have h218 : CO K K C := Or.inl h28
  have h219 : NC K C L := «lemma:rightangleNC» K C L h82
  have h220 : SS D D K C := «lemma:samesidereflexive» K C D h208
  have h221 : (BE C c D) ∨ (c = D) ∨ (BE C D c) := Or.inl h84
  have h222 : RA C D c := «lemma:ray4» C c D (Or.inl h84) h211
  have h223 : SS D c K C := «lemma:sameside2» D D K C C c h220 h217 h222
  have h224 : (BE K c L) ∨ (c = L) ∨ (BE K L c) := Or.inl h85
  have h225 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr (h85))) h214
  have h226 : SS D L K C := «lemma:sameside2» D c K C K L h223 h218 h225
  have h227 : BE C b B := «axiom:betweennesssymmetry» B b C h77
  have h228 : (BE C b B) ∨ (b = B) ∨ (BE C B b) := Or.inl h227
  have h229 : RA C B b := «lemma:ray4» C b B (Or.inl h227) h212
  have h230 : SS B B K C := «lemma:samesidereflexive» K C B h209
  have h231 : SS B b K C := «lemma:sameside2» B B K C C b h230 h217 h229
  have h232 : (BE K b H) ∨ (b = H) ∨ (BE K H b) := h171
  have h233 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr (h78))) h215
  have h234 : SS B H K C := «lemma:sameside2» B b K C K H h231 h218 h233
  have h235 : SS L D K C := («lemma:samesidesymmetric» D L K C h226).1
  have h236 : OS L K C B := «lemma:planeseparation» L D K C B h235 h210
  have h237 : OS B K C L := «lemma:oppositesidesymmetric» L K C B h236
  have h238 : SS H B K C := («lemma:samesidesymmetric» B H K C h234).1
  have h239 : OS H K C L := «lemma:planeseparation» H B K C L h238 h237
  have h240 : OS L K C H := «lemma:oppositesidesymmetric» H K C L h239
  obtain ⟨h, h241⟩ := id h240
  have h242 : BE L h H := h241.1
  have h243 : CO K C h := h241.2.1
  have h244 : CO L h H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h242))))
  have h245 : CO L H h := («lemma:collinearorder» L h H h244).2.2.2.1
  have h246 : CO L H C := («lemma:collinearorder» C L H h213).2.1
  have h247 : NE L H := («lemma:betweennotequal» L h H h242).2.2
  have h248 : L = L := «cn:equalityreflexive» L
  have h249 : CO L H L := Or.inr (Or.inl h248)
  have h256 : h = C := by
    have hf : (NE h C) → False := by
      intro h250
      have h251 : CO h C L := «lemma:collinear5» L H h C L h247 h245 h246 h249
      have h252 : CO h C K := («lemma:collinearorder» K C h h243).2.2.2.2
      have h253 : CO C L K := «lemma:collinear4» h C L K h251 h252 h250
      have h254 : CO K C L := («lemma:collinearorder» C L K h253).2.2.1
      have h255 : NC K C L := h219
      exact nc_co_false h255 h254
    exact Classical.byContradiction hf
  have h257 : BE L C H := by subst h256; exact h242
  have h258 : RR H C K := «lemma:8.2» K C H h76
  have h259 : BE H C L := «axiom:betweennesssymmetry» L C H h257
  have h260 : TA H L J C := «lemma:III.16C» J K P Q C H L h1 h5 h259 h258
  have h261 : NC K D E := («lemma:NCorder» D K E h66).1
  have h262 : NC K D C := («lemma:NCorder» C K D h59).2.1
  have h263 : OS E K D C := «lemma:oppositesidesymmetric» C K D E h58
  have h264 : NE D E := («lemma:NCdistinct» D E A h19).1
  have h265 : NE D C := («lemma:NCdistinct» K D C h262).2.1
  have h266 : CO D M L := «lemma:erectedperpendicularunique3» K D M L h89 h83
  have h267 : NE K d := («lemma:betweennotequal» K d M h92).2.1
  have h268 : NE K c := («lemma:betweennotequal» K c L h85).2.1
  have h269 : D = D := «cn:equalityreflexive» D
  have h270 : CO K D D := Or.inr (Or.inr (Or.inl h269))
  have h271 : CO K K D := Or.inl h28
  have h272 : NC K D M := «lemma:rightangleNC» K D M h89
  have h273 : SS E E K D := «lemma:samesidereflexive» K D E h261
  have h274 : (BE D d E) ∨ (d = E) ∨ (BE D E d) := Or.inl h91
  have h275 : RA D E d := «lemma:ray4» D d E (Or.inl h91) h264
  have h276 : SS E d K D := «lemma:sameside2» E E K D D d h273 h270 h275
  have h277 : (BE K d M) ∨ (d = M) ∨ (BE K M d) := Or.inl h92
  have h278 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr (h92))) h267
  have h279 : SS E M K D := «lemma:sameside2» E d K D K M h276 h271 h278
  have h280 : BE D c C := «axiom:betweennesssymmetry» C c D h84
  have h281 : (BE D c C) ∨ (c = C) ∨ (BE D C c) := Or.inl h280
  have h282 : RA D C c := «lemma:ray4» D c C (Or.inl h280) h265
  have h283 : SS C C K D := «lemma:samesidereflexive» K D C h262
  have h284 : SS C c K D := «lemma:sameside2» C C K D D c h283 h270 h282
  have h285 : (BE K c L) ∨ (c = L) ∨ (BE K L c) := h224
  have h286 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr (h85))) h268
  have h287 : SS C L K D := «lemma:sameside2» C c K D K L h284 h271 h286
  have h288 : SS M E K D := («lemma:samesidesymmetric» E M K D h279).1
  have h289 : OS M K D C := «lemma:planeseparation» M E K D C h288 h263
  have h290 : OS C K D M := «lemma:oppositesidesymmetric» M K D C h289
  have h291 : SS L C K D := («lemma:samesidesymmetric» C L K D h287).1
  have h292 : OS L K D M := «lemma:planeseparation» L C K D M h291 h290
  have h293 : OS M K D L := «lemma:oppositesidesymmetric» L K D M h292
  obtain ⟨i, h294⟩ := id h293
  have h295 : BE M i L := h294.1
  have h296 : CO K D i := h294.2.1
  have h297 : CO M i L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h295))))
  have h298 : CO M L i := («lemma:collinearorder» M i L h297).2.2.2.1
  have h299 : CO M L D := («lemma:collinearorder» D M L h266).2.1
  have h300 : NE M L := («lemma:betweennotequal» M i L h295).2.2
  have h301 : M = M := «cn:equalityreflexive» M
  have h302 : CO M L M := Or.inr (Or.inl h301)
  have h309 : i = D := by
    have hf : (NE i D) → False := by
      intro h303
      have h304 : CO i D M := «lemma:collinear5» M L i D M h300 h298 h299 h302
      have h305 : CO i D K := («lemma:collinearorder» K D i h296).2.2.2.2
      have h306 : CO D M K := «lemma:collinear4» i D M K h304 h305 h303
      have h307 : CO K D M := («lemma:collinearorder» D M K h306).2.2.1
      have h308 : NC K D M := h272
      exact nc_co_false h308 h307
    exact Classical.byContradiction hf
  have h310 : BE M D L := by subst h309; exact h295
  have h311 : RR L D K := «lemma:8.2» K D L h83
  have h312 : BE L D M := «axiom:betweennesssymmetry» M D L h310
  have h313 : TA L M J D := «lemma:III.16C» J K P Q D L M h1 h6 h312 h311
  have h314 : NC K E A := («lemma:NCorder» E K A h39).1
  have h315 : NC K E D := («lemma:NCorder» D K E h66).2.1
  have h316 : OS A K E D := «lemma:oppositesidesymmetric» D K E A h65
  have h317 : NE E A := («lemma:NCdistinct» E A B h21).1
  have h318 : NE E D := («lemma:NCdistinct» K E D h315).2.1
  have h319 : CO E N M := «lemma:erectedperpendicularunique3» K E N M h96 h90
  have h320 : NE K e := («lemma:betweennotequal» K e N h99).2.1
  have h321 : NE K d := («lemma:betweennotequal» K d M h92).2.1
  have h322 : E = E := «cn:equalityreflexive» E
  have h323 : CO K E E := Or.inr (Or.inr (Or.inl h322))
  have h324 : CO K K E := Or.inl h28
  have h325 : NC K E N := «lemma:rightangleNC» K E N h96
  have h326 : SS A A K E := «lemma:samesidereflexive» K E A h314
  have h327 : (BE E e A) ∨ (e = A) ∨ (BE E A e) := Or.inl h98
  have h328 : RA E A e := «lemma:ray4» E e A (Or.inl h98) h317
  have h329 : SS A e K E := «lemma:sameside2» A A K E E e h326 h323 h328
  have h330 : (BE K e N) ∨ (e = N) ∨ (BE K N e) := h126
  have h331 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr (h99))) h320
  have h332 : SS A N K E := «lemma:sameside2» A e K E K N h329 h324 h331
  have h333 : BE E d D := «axiom:betweennesssymmetry» D d E h91
  have h334 : (BE E d D) ∨ (d = D) ∨ (BE E D d) := Or.inl h333
  have h335 : RA E D d := «lemma:ray4» E d D (Or.inl h333) h318
  have h336 : SS D D K E := «lemma:samesidereflexive» K E D h315
  have h337 : SS D d K E := «lemma:sameside2» D D K E E d h336 h323 h335
  have h338 : (BE K d M) ∨ (d = M) ∨ (BE K M d) := h277
  have h339 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr (h92))) h321
  have h340 : SS D M K E := «lemma:sameside2» D d K E K M h337 h324 h339
  have h341 : SS N A K E := («lemma:samesidesymmetric» A N K E h332).1
  have h342 : OS N K E D := «lemma:planeseparation» N A K E D h341 h316
  have h343 : OS D K E N := «lemma:oppositesidesymmetric» N K E D h342
  have h344 : SS M D K E := («lemma:samesidesymmetric» D M K E h340).1
  have h345 : OS M K E N := «lemma:planeseparation» M D K E N h344 h343
  have h346 : OS N K E M := «lemma:oppositesidesymmetric» M K E N h345
  obtain ⟨j, h347⟩ := id h346
  have h348 : BE N j M := h347.1
  have h349 : CO K E j := h347.2.1
  have h350 : CO N j M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h348))))
  have h351 : CO N M j := («lemma:collinearorder» N j M h350).2.2.2.1
  have h352 : CO N M E := («lemma:collinearorder» E N M h319).2.1
  have h353 : NE N M := («lemma:betweennotequal» N j M h348).2.2
  have h354 : N = N := «cn:equalityreflexive» N
  have h355 : CO N M N := Or.inr (Or.inl h354)
  have h362 : j = E := by
    have hf : (NE j E) → False := by
      intro h356
      have h357 : CO j E N := «lemma:collinear5» N M j E N h353 h351 h352 h355
      have h358 : CO j E K := («lemma:collinearorder» K E j h349).2.2.2.2
      have h359 : CO E N K := «lemma:collinear4» j E N K h357 h358 h356
      have h360 : CO K E N := («lemma:collinearorder» E N K h359).2.2.1
      have h361 : NC K E N := h325
      exact nc_co_false h361 h360
    exact Classical.byContradiction hf
  have h363 : BE N E M := by subst h362; exact h348
  have h364 : RR M E K := «lemma:8.2» K E M h90
  have h365 : BE M E N := «axiom:betweennesssymmetry» N E M h363
  have h366 : TA M N J E := «lemma:III.16C» J K P Q E M N h1 h7 h365 h364
  have h367 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h4
  have h368 : EE P Q K A := «lemma:congruencesymmetric» K A P Q h36
  have h369 : EE P Q K B := «lemma:congruencesymmetric» K B P Q h367
  have h370 : EE P Q K B := «lemma:congruencesymmetric» K B P Q h367
  have h371 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h36 h370
  have h372 : NE A K := («lemma:NCdistinct» A K B h45).1
  have h373 : NE A a := («lemma:betweennotequal» A a B h70).2.1
  have h374 : NE A B := («lemma:betweennotequal» A a B h70).2.2
  have h375 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := h115
  have h376 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h374
  have h377 : (BE A K K) ∨ (K = K) ∨ (BE A K K) := Or.inr (Or.inl h28)
  have h378 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl h28)) h372
  have h379 : NC A a K := «lemma:rightangleNC» A a K h73
  have h380 : NC K A a := («lemma:NCorder» A a K h379).2.2.1
  have h381 : TR K A a := h380
  have h382 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h383 : (BE K G a) ∨ (G = a) ∨ (BE K a G) := Or.inr (Or.inr (h71))
  have h384 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h382
  have h385 : NC K A G := «lemma:rightangleNC» K A G h68
  have h386 : NC G K A := («lemma:NCorder» K A G h385).2.2.1
  have h387 : TR G K A := h386
  have h388 : NE K A := («lemma:NCdistinct» K A G h385).1
  have h389 : A = A := «cn:equalityreflexive» A
  have h390 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := Or.inr (Or.inl h110)
  have h391 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h389)) h388
  have h392 : EE K G K G := «cn:congruencereflexive» K G
  have h393 : EE A G B G := «lemma:hypotenuseleg» K A G K B G h68 h69 h392 h371
  have h394 : NC K A B := («lemma:NCorder» A K B h45).1
  have h395 : TR K A B := h394
  have h396 : EA K A B K A B := «lemma:equalanglesreflexive» K A B h394
  have h397 : EA K A a K A a := «lemma:equalanglesreflexive» K A a h380
  have h398 : NC A K a := («lemma:NCorder» K A a h380).1
  have h399 : EA A K a A K a := «lemma:equalanglesreflexive» A K a h398
  have h400 : A = A := h110
  have h401 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := h390
  have h402 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h400)) h388
  have h403 : EA A K a A K G := «lemma:equalangleshelper» A K a A K a A G h399 h402 h384
  have h404 : EA G K A G K A := «lemma:equalanglesreflexive» G K A h386
  have h405 : EE G A G A := «cn:congruencereflexive» G A
  have h406 : EE B G A G := «lemma:congruencesymmetric» A G B G h393
  have h407 : EE K B K A := «lemma:congruencetransitive» K B P Q K A h367 h368
  have h408 : EE K C K B := «lemma:congruencetransitive» K C P Q K B h49 h370
  have h409 : EE P Q K C := «lemma:congruencesymmetric» K C P Q h49
  have h410 : EE K B K C := «lemma:congruencetransitive» K B P Q K C h367 h409
  have h411 : NE B K := («lemma:NCdistinct» B K C h52).1
  have h412 : NE B b := («lemma:betweennotequal» B b C h77).2.1
  have h413 : NE B C := («lemma:betweennotequal» B b C h77).2.2
  have h414 : (BE B b C) ∨ (b = C) ∨ (BE B C b) := h168
  have h415 : RA B C b := «lemma:ray4» B b C (Or.inl h77) h413
  have h416 : (BE B K K) ∨ (K = K) ∨ (BE B K K) := Or.inr (Or.inl h28)
  have h417 : RA B K K := «lemma:ray4» B K K (Or.inr (Or.inl h28)) h411
  have h418 : NC B b K := «lemma:rightangleNC» B b K h80
  have h419 : NC K B b := («lemma:NCorder» B b K h418).2.2.1
  have h420 : TR K B b := h419
  have h421 : NE K b := («lemma:betweennotequal» K b H h78).2.1
  have h422 : (BE K H b) ∨ (H = b) ∨ (BE K b H) := Or.inr (Or.inr (h78))
  have h423 : RA K b H := «lemma:ray4» K H b (Or.inr (Or.inr (h78))) h421
  have h424 : NC K B H := «lemma:rightangleNC» K B H h75
  have h425 : NC H K B := («lemma:NCorder» K B H h424).2.2.1
  have h426 : TR H K B := h425
  have h427 : NE K B := («lemma:NCdistinct» K B H h424).1
  have h428 : B = B := «cn:equalityreflexive» B
  have h429 : (BE K B B) ∨ (B = B) ∨ (BE K B B) := Or.inr (Or.inl h163)
  have h430 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl h428)) h427
  have h431 : EE K H K H := «cn:congruencereflexive» K H
  have h432 : EE B H C H := «lemma:hypotenuseleg» K B H K C H h75 h76 h431 h410
  have h433 : NC B K C := h50.2
  have h434 : NC K B C := («lemma:NCorder» B K C h433).1
  have h435 : TR K B C := h434
  have h436 : EE B C A B := h29
  have h437 : (EA B K C A K B) ∧ (EA C B K B A K) ∧ (EA K C B K B A) := «proposition:08» K B C K A B h435 h395 h407 h408 h436
  have h438 : EA C B K B A K := h437.2.1
  have h439 : NC C B K := («lemma:NCorder» K C B h209).2.1
  have h440 : EA K B C C B K := «lemma:ABCequalsCBA» K B C h434
  have h441 : EA K B C B A K := «lemma:equalanglestransitive» K B C C B K B A K h440 h438
  have h442 : NC B A K := («lemma:NCorder» K B A h156).2.1
  have h443 : EA B A K K A B := «lemma:ABCequalsCBA» B A K h442
  have h444 : EA K B C K A B := «lemma:equalanglestransitive» K B C B A K K A B h441 h443
  have h445 : NE A a := («lemma:betweennotequal» A a B h70).2.1
  have h446 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := h115
  have h447 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h374
  have h448 : EA K B C K A a := «lemma:equalangleshelper» K B C K A B K a h444 h378 h447
  have h449 : EA K A a K B C := «lemma:equalanglessymmetric» K B C K A a h448
  have h450 : EA K A a K B b := «lemma:equalangleshelper» K A a K B C K b h449 h417 h415
  have h451 : EA K B b K A a := «lemma:equalanglessymmetric» K A a K B b h450
  have h452 : EA B b K A a K := «lemma:Euclid4» B b K A a K h80 h73
  have h453 : NC A a K := «lemma:rightangleNC» A a K h73
  have h454 : NC K A a := («lemma:NCorder» A K a h398).1
  have h455 : TR K A a := h454
  have h456 : (EE B b A a) ∧ (EE K b K a) ∧ (EA B K b A K a) := «proposition:26B» K B b K A a h420 h455 h451 h452 h407
  have h457 : EA B K b A K a := h456.2.2
  have h458 : EA A K a B K b := «lemma:equalanglessymmetric» B K b A K a h457
  have h459 : EA A K a B K H := «lemma:equalangleshelper» A K a B K b B H h458 h430 h423
  have h460 : EA B K H A K a := «lemma:equalanglessymmetric» A K a B K H h459
  have h461 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h462 : (BE K G a) ∨ (G = a) ∨ (BE K a G) := h383
  have h463 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h461
  have h464 : A = A := h110
  have h465 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := h390
  have h466 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h464)) h388
  have h467 : EA B K H A K G := «lemma:equalangleshelper» B K H A K a A G h460 h466 h463
  have h468 : NC B K H := («lemma:NCorder» K B H h424).1
  have h469 : EA H K B B K H := «lemma:ABCequalsCBA» H K B h425
  have h470 : EA H K B A K G := «lemma:equalanglestransitive» H K B B K H A K G h469 h467
  have h471 : NC A K G := («lemma:NCorder» K A G h385).1
  have h472 : EA A K G G K A := «lemma:ABCequalsCBA» A K G h471
  have h473 : EA H K B G K A := «lemma:equalanglestransitive» H K B A K G G K A h470 h472
  have h474 : NC K A G := «lemma:rightangleNC» K A G h68
  have h475 : NC G K A := («lemma:NCorder» K A G h474).2.2.1
  have h476 : TR G K A := h475
  have h477 : EA K B H K A G := «lemma:Euclid4» K B H K A G h75 h68
  have h478 : (EE H K G K) ∧ (EE H B G A) ∧ (EA K H B K G A) := «proposition:26A» H K B G K A h426 h476 h473 h477 h407
  have h479 : EE H B G A := h478.2.1
  have h480 : EE K C K A := «lemma:congruencetransitive» K C K B K A h408 h407
  have h481 : EE K D K B := «lemma:congruencetransitive» K D P Q K B h56 h370
  have h482 : EE P Q K D := «lemma:congruencesymmetric» K D P Q h56
  have h483 : EE K C K D := «lemma:congruencetransitive» K C P Q K D h49 h482
  have h484 : NE C K := («lemma:NCdistinct» C K D h59).1
  have h485 : NE C c := («lemma:betweennotequal» C c D h84).2.1
  have h486 : NE C D := («lemma:betweennotequal» C c D h84).2.2
  have h487 : (BE C c D) ∨ (c = D) ∨ (BE C D c) := h221
  have h488 : RA C D c := «lemma:ray4» C c D (Or.inl h84) h486
  have h489 : (BE C K K) ∨ (K = K) ∨ (BE C K K) := Or.inr (Or.inl h28)
  have h490 : RA C K K := «lemma:ray4» C K K (Or.inr (Or.inl h28)) h484
  have h491 : NC C c K := «lemma:rightangleNC» C c K h87
  have h492 : NC K C c := («lemma:NCorder» C c K h491).2.2.1
  have h493 : TR K C c := h492
  have h494 : NE K c := («lemma:betweennotequal» K c L h85).2.1
  have h495 : (BE K L c) ∨ (L = c) ∨ (BE K c L) := Or.inr (Or.inr (h85))
  have h496 : RA K c L := «lemma:ray4» K L c (Or.inr (Or.inr (h85))) h494
  have h497 : NC K C L := «lemma:rightangleNC» K C L h82
  have h498 : NC L K C := («lemma:NCorder» K C L h497).2.2.1
  have h499 : TR L K C := h498
  have h500 : NE K C := («lemma:NCdistinct» K C L h497).1
  have h501 : C = C := «cn:equalityreflexive» C
  have h502 : (BE K C C) ∨ (C = C) ∨ (BE K C C) := Or.inr (Or.inl h216)
  have h503 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl h501)) h500
  have h504 : EE K L K L := «cn:congruencereflexive» K L
  have h505 : EE C L D L := «lemma:hypotenuseleg» K C L K D L h82 h83 h504 h483
  have h506 : NC C K D := h57.2
  have h507 : NC K C D := («lemma:NCorder» C K D h506).1
  have h508 : TR K C D := h507
  have h509 : EE C D A B := h30
  have h510 : (EA C K D A K B) ∧ (EA D C K B A K) ∧ (EA K D C K B A) := «proposition:08» K C D K A B h508 h395 h480 h481 h509
  have h511 : EA D C K B A K := h510.2.1
  have h512 : NC D C K := («lemma:NCorder» K D C h262).2.1
  have h513 : EA K C D D C K := «lemma:ABCequalsCBA» K C D h507
  have h514 : EA K C D B A K := «lemma:equalanglestransitive» K C D D C K B A K h513 h511
  have h515 : NC B A K := («lemma:NCorder» K B A h156).2.1
  have h516 : EA B A K K A B := «lemma:ABCequalsCBA» B A K h515
  have h517 : EA K C D K A B := «lemma:equalanglestransitive» K C D B A K K A B h514 h516
  have h518 : NE A a := («lemma:betweennotequal» A a B h70).2.1
  have h519 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := h115
  have h520 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h374
  have h521 : EA K C D K A a := «lemma:equalangleshelper» K C D K A B K a h517 h378 h520
  have h522 : EA K A a K C D := «lemma:equalanglessymmetric» K C D K A a h521
  have h523 : EA K A a K C c := «lemma:equalangleshelper» K A a K C D K c h522 h490 h488
  have h524 : EA K C c K A a := «lemma:equalanglessymmetric» K A a K C c h523
  have h525 : EA C c K A a K := «lemma:Euclid4» C c K A a K h87 h73
  have h526 : NC A a K := «lemma:rightangleNC» A a K h73
  have h527 : NC K A a := («lemma:NCorder» A K a h398).1
  have h528 : TR K A a := h527
  have h529 : (EE C c A a) ∧ (EE K c K a) ∧ (EA C K c A K a) := «proposition:26B» K C c K A a h493 h528 h524 h525 h480
  have h530 : EA C K c A K a := h529.2.2
  have h531 : EA A K a C K c := «lemma:equalanglessymmetric» C K c A K a h530
  have h532 : EA A K a C K L := «lemma:equalangleshelper» A K a C K c C L h531 h503 h496
  have h533 : EA C K L A K a := «lemma:equalanglessymmetric» A K a C K L h532
  have h534 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h535 : (BE K G a) ∨ (G = a) ∨ (BE K a G) := h383
  have h536 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h534
  have h537 : A = A := h110
  have h538 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := h390
  have h539 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h537)) h388
  have h540 : EA C K L A K G := «lemma:equalangleshelper» C K L A K a A G h533 h539 h536
  have h541 : NC C K L := («lemma:NCorder» K C L h497).1
  have h542 : EA L K C C K L := «lemma:ABCequalsCBA» L K C h498
  have h543 : EA L K C A K G := «lemma:equalanglestransitive» L K C C K L A K G h542 h540
  have h544 : NC A K G := («lemma:NCorder» K A G h474).1
  have h545 : EA A K G G K A := «lemma:ABCequalsCBA» A K G h544
  have h546 : EA L K C G K A := «lemma:equalanglestransitive» L K C A K G G K A h543 h545
  have h547 : NC K A G := «lemma:rightangleNC» K A G h68
  have h548 : NC G K A := («lemma:NCorder» K A G h547).2.2.1
  have h549 : TR G K A := h548
  have h550 : EA K C L K A G := «lemma:Euclid4» K C L K A G h82 h68
  have h551 : (EE L K G K) ∧ (EE L C G A) ∧ (EA K L C K G A) := «proposition:26A» L K C G K A h499 h549 h546 h550 h480
  have h552 : EE L C G A := h551.2.1
  have h553 : EE K D K A := «lemma:congruencetransitive» K D K B K A h481 h407
  have h554 : EE K E K B := «lemma:congruencetransitive» K E P Q K B h63 h370
  have h555 : EE P Q K E := «lemma:congruencesymmetric» K E P Q h63
  have h556 : EE K D K E := «lemma:congruencetransitive» K D P Q K E h56 h555
  have h557 : NE D K := («lemma:NCdistinct» D K E h66).1
  have h558 : NE D d := («lemma:betweennotequal» D d E h91).2.1
  have h559 : NE D E := («lemma:betweennotequal» D d E h91).2.2
  have h560 : (BE D d E) ∨ (d = E) ∨ (BE D E d) := h274
  have h561 : RA D E d := «lemma:ray4» D d E (Or.inl h91) h559
  have h562 : (BE D K K) ∨ (K = K) ∨ (BE D K K) := Or.inr (Or.inl h28)
  have h563 : RA D K K := «lemma:ray4» D K K (Or.inr (Or.inl h28)) h557
  have h564 : NC D d K := «lemma:rightangleNC» D d K h94
  have h565 : NC K D d := («lemma:NCorder» D d K h564).2.2.1
  have h566 : TR K D d := h565
  have h567 : NE K d := («lemma:betweennotequal» K d M h92).2.1
  have h568 : (BE K M d) ∨ (M = d) ∨ (BE K d M) := Or.inr (Or.inr (h92))
  have h569 : RA K d M := «lemma:ray4» K M d (Or.inr (Or.inr (h92))) h567
  have h570 : NC K D M := «lemma:rightangleNC» K D M h89
  have h571 : NC M K D := («lemma:NCorder» K D M h570).2.2.1
  have h572 : TR M K D := h571
  have h573 : NE K D := («lemma:NCdistinct» K D M h570).1
  have h574 : D = D := «cn:equalityreflexive» D
  have h575 : (BE K D D) ∨ (D = D) ∨ (BE K D D) := Or.inr (Or.inl h269)
  have h576 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl h574)) h573
  have h577 : EE K M K M := «cn:congruencereflexive» K M
  have h578 : EE D M E M := «lemma:hypotenuseleg» K D M K E M h89 h90 h577 h556
  have h579 : NC D K E := h64.2
  have h580 : NC K D E := («lemma:NCorder» D K E h579).1
  have h581 : TR K D E := h580
  have h582 : EE D E A B := h31
  have h583 : (EA D K E A K B) ∧ (EA E D K B A K) ∧ (EA K E D K B A) := «proposition:08» K D E K A B h581 h395 h553 h554 h582
  have h584 : EA E D K B A K := h583.2.1
  have h585 : NC E D K := («lemma:NCorder» K E D h315).2.1
  have h586 : EA K D E E D K := «lemma:ABCequalsCBA» K D E h580
  have h587 : EA K D E B A K := «lemma:equalanglestransitive» K D E E D K B A K h586 h584
  have h588 : NC B A K := («lemma:NCorder» K B A h156).2.1
  have h589 : EA B A K K A B := «lemma:ABCequalsCBA» B A K h588
  have h590 : EA K D E K A B := «lemma:equalanglestransitive» K D E B A K K A B h587 h589
  have h591 : NE A a := («lemma:betweennotequal» A a B h70).2.1
  have h592 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := h115
  have h593 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h374
  have h594 : EA K D E K A a := «lemma:equalangleshelper» K D E K A B K a h590 h378 h593
  have h595 : EA K A a K D E := «lemma:equalanglessymmetric» K D E K A a h594
  have h596 : EA K A a K D d := «lemma:equalangleshelper» K A a K D E K d h595 h563 h561
  have h597 : EA K D d K A a := «lemma:equalanglessymmetric» K A a K D d h596
  have h598 : EA D d K A a K := «lemma:Euclid4» D d K A a K h94 h73
  have h599 : NC A a K := «lemma:rightangleNC» A a K h73
  have h600 : NC K A a := («lemma:NCorder» A K a h398).1
  have h601 : TR K A a := h600
  have h602 : (EE D d A a) ∧ (EE K d K a) ∧ (EA D K d A K a) := «proposition:26B» K D d K A a h566 h601 h597 h598 h553
  have h603 : EA D K d A K a := h602.2.2
  have h604 : EA A K a D K d := «lemma:equalanglessymmetric» D K d A K a h603
  have h605 : EA A K a D K M := «lemma:equalangleshelper» A K a D K d D M h604 h576 h569
  have h606 : EA D K M A K a := «lemma:equalanglessymmetric» A K a D K M h605
  have h607 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h608 : (BE K G a) ∨ (G = a) ∨ (BE K a G) := h383
  have h609 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h607
  have h610 : A = A := h110
  have h611 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := h390
  have h612 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h610)) h388
  have h613 : EA D K M A K G := «lemma:equalangleshelper» D K M A K a A G h606 h612 h609
  have h614 : NC D K M := («lemma:NCorder» K D M h570).1
  have h615 : EA M K D D K M := «lemma:ABCequalsCBA» M K D h571
  have h616 : EA M K D A K G := «lemma:equalanglestransitive» M K D D K M A K G h615 h613
  have h617 : NC A K G := («lemma:NCorder» K A G h547).1
  have h618 : EA A K G G K A := «lemma:ABCequalsCBA» A K G h617
  have h619 : EA M K D G K A := «lemma:equalanglestransitive» M K D A K G G K A h616 h618
  have h620 : NC K A G := «lemma:rightangleNC» K A G h68
  have h621 : NC G K A := («lemma:NCorder» K A G h620).2.2.1
  have h622 : TR G K A := h621
  have h623 : EA K D M K A G := «lemma:Euclid4» K D M K A G h89 h68
  have h624 : (EE M K G K) ∧ (EE M D G A) ∧ (EA K M D K G A) := «proposition:26A» M K D G K A h572 h622 h619 h623 h553
  have h625 : EE M D G A := h624.2.1
  have h626 : EE K E K A := «lemma:congruencetransitive» K E K B K A h554 h407
  have h627 : EE K A K B := «lemma:congruencetransitive» K A P Q K B h36 h370
  have h628 : EE P Q K A := «lemma:congruencesymmetric» K A P Q h36
  have h629 : EE K E K A := «lemma:congruencetransitive» K E K B K A h554 h407
  have h630 : NE E K := («lemma:NCdistinct» E K A h39).1
  have h631 : NE E e := («lemma:betweennotequal» E e A h98).2.1
  have h632 : NE E A := («lemma:betweennotequal» E e A h98).2.2
  have h633 : (BE E e A) ∨ (e = A) ∨ (BE E A e) := h327
  have h634 : RA E A e := «lemma:ray4» E e A (Or.inl h98) h632
  have h635 : (BE E K K) ∨ (K = K) ∨ (BE E K K) := Or.inr (Or.inl h28)
  have h636 : RA E K K := «lemma:ray4» E K K (Or.inr (Or.inl h28)) h630
  have h637 : NC E e K := «lemma:rightangleNC» E e K h101
  have h638 : NC K E e := («lemma:NCorder» E e K h637).2.2.1
  have h639 : TR K E e := h638
  have h640 : NE K e := («lemma:betweennotequal» K e N h99).2.1
  have h641 : (BE K N e) ∨ (N = e) ∨ (BE K e N) := Or.inr (Or.inr (h99))
  have h642 : RA K e N := «lemma:ray4» K N e (Or.inr (Or.inr (h99))) h640
  have h643 : NC K E N := «lemma:rightangleNC» K E N h96
  have h644 : NC N K E := («lemma:NCorder» K E N h643).2.2.1
  have h645 : TR N K E := h644
  have h646 : NE K E := («lemma:NCdistinct» K E N h643).1
  have h647 : E = E := «cn:equalityreflexive» E
  have h648 : (BE K E E) ∨ (E = E) ∨ (BE K E E) := Or.inr (Or.inl h322)
  have h649 : RA K E E := «lemma:ray4» K E E (Or.inr (Or.inl h647)) h646
  have h650 : EE K N K N := «cn:congruencereflexive» K N
  have h651 : EE E N A N := «lemma:hypotenuseleg» K E N K A N h96 h97 h650 h629
  have h652 : NC E K A := h37.2
  have h653 : NC K E A := («lemma:NCorder» E K A h652).1
  have h654 : TR K E A := h653
  have h655 : EE E A A B := h32
  have h656 : (EA E K A A K B) ∧ (EA A E K B A K) ∧ (EA K A E K B A) := «proposition:08» K E A K A B h654 h395 h629 h627 h655
  have h657 : EA A E K B A K := h656.2.1
  have h658 : NC A E K := («lemma:NCorder» K A E h103).2.1
  have h659 : EA K E A A E K := «lemma:ABCequalsCBA» K E A h653
  have h660 : EA K E A B A K := «lemma:equalanglestransitive» K E A A E K B A K h659 h657
  have h661 : NC B A K := («lemma:NCorder» K B A h156).2.1
  have h662 : EA B A K K A B := «lemma:ABCequalsCBA» B A K h661
  have h663 : EA K E A K A B := «lemma:equalanglestransitive» K E A B A K K A B h660 h662
  have h664 : NE A a := («lemma:betweennotequal» A a B h70).2.1
  have h665 : (BE A a B) ∨ (a = B) ∨ (BE A B a) := h115
  have h666 : RA A B a := «lemma:ray4» A a B (Or.inl h70) h374
  have h667 : EA K E A K A a := «lemma:equalangleshelper» K E A K A B K a h663 h378 h666
  have h668 : EA K A a K E A := «lemma:equalanglessymmetric» K E A K A a h667
  have h669 : EA K A a K E e := «lemma:equalangleshelper» K A a K E A K e h668 h636 h634
  have h670 : EA K E e K A a := «lemma:equalanglessymmetric» K A a K E e h669
  have h671 : EA E e K A a K := «lemma:Euclid4» E e K A a K h101 h73
  have h672 : NC A a K := «lemma:rightangleNC» A a K h73
  have h673 : NC K A a := («lemma:NCorder» A K a h398).1
  have h674 : TR K A a := h673
  have h675 : (EE E e A a) ∧ (EE K e K a) ∧ (EA E K e A K a) := «proposition:26B» K E e K A a h639 h674 h670 h671 h629
  have h676 : EA E K e A K a := h675.2.2
  have h677 : EA A K a E K e := «lemma:equalanglessymmetric» E K e A K a h676
  have h678 : EA A K a E K N := «lemma:equalangleshelper» A K a E K e E N h677 h649 h642
  have h679 : EA E K N A K a := «lemma:equalanglessymmetric» A K a E K N h678
  have h680 : NE K a := («lemma:betweennotequal» K a G h71).2.1
  have h681 : (BE K G a) ∨ (G = a) ∨ (BE K a G) := h383
  have h682 : RA K a G := «lemma:ray4» K G a (Or.inr (Or.inr (h71))) h680
  have h683 : A = A := h110
  have h684 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := h390
  have h685 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h683)) h388
  have h686 : EA E K N A K G := «lemma:equalangleshelper» E K N A K a A G h679 h685 h682
  have h687 : NC E K N := («lemma:NCorder» K E N h643).1
  have h688 : EA N K E E K N := «lemma:ABCequalsCBA» N K E h644
  have h689 : EA N K E A K G := «lemma:equalanglestransitive» N K E E K N A K G h688 h686
  have h690 : NC A K G := («lemma:NCorder» K A G h620).1
  have h691 : EA A K G G K A := «lemma:ABCequalsCBA» A K G h690
  have h692 : EA N K E G K A := «lemma:equalanglestransitive» N K E A K G G K A h689 h691
  have h693 : NC K A G := «lemma:rightangleNC» K A G h68
  have h694 : NC G K A := («lemma:NCorder» K A G h693).2.2.1
  have h695 : TR G K A := h694
  have h696 : EA K E N K A G := «lemma:Euclid4» K E N K A G h96 h68
  have h697 : (EE N K G K) ∧ (EE N E G A) ∧ (EA K N E K G A) := «proposition:26A» N K E G K A h645 h695 h692 h696 h629
  have h698 : EE N E G A := h697.2.1
  have h699 : EE A G G A := («lemma:congruenceflip» G A G A h405).2.1
  have h700 : EE B G A G := «lemma:congruencesymmetric» A G B G h393
  have h701 : EE B G G A := «lemma:congruencetransitive» B G A G G A h700 h699
  have h702 : EE G B G A := («lemma:congruenceflip» B G A G h700).1
  have h703 : EE B H G A := («lemma:congruenceflip» H B G A h479).2.1
  have h704 : EE C H B H := «lemma:congruencesymmetric» B H C H h432
  have h705 : EE C H G A := «lemma:congruencetransitive» C H B H G A h704 h703
  have h706 : EE H C G A := («lemma:congruenceflip» C H G A h705).2.1
  have h707 : EE C L G A := («lemma:congruenceflip» L C G A h552).2.1
  have h708 : EE D L C L := «lemma:congruencesymmetric» C L D L h505
  have h709 : EE D L G A := «lemma:congruencetransitive» D L C L G A h708 h707
  have h710 : EE L D G A := («lemma:congruenceflip» D L G A h709).2.1
  have h711 : EE D M G A := («lemma:congruenceflip» M D G A h625).2.1
  have h712 : EE E M D M := «lemma:congruencesymmetric» D M E M h578
  have h713 : EE E M G A := «lemma:congruencetransitive» E M D M G A h712 h711
  have h714 : EE M E G A := («lemma:congruenceflip» E M G A h713).2.1
  have h715 : EE E N G A := («lemma:congruenceflip» N E G A h698).2.1
  have h716 : EE A N E N := «lemma:congruencesymmetric» E N A N h651
  have h717 : EE A N G A := «lemma:congruencetransitive» A N E N G A h716 h715
  have h718 : EE N A G A := («lemma:congruenceflip» A N G A h717).2.1
  have h719 : EE G A N A := «lemma:congruencesymmetric» N A G A h718
  have h720 : EE G A A G := («lemma:congruenceflip» A G G A h699).1
  have h721 : EE G B N A := «lemma:congruencetransitive» G B G A N A h702 h719
  have h722 : EE B H A G := «lemma:congruencetransitive» B H G A A G h703 h720
  have h723 : EE G H N G := «cn:sumofparts» G B N A H G h721 h722 h206 h153
  have h724 : EE H C N A := «lemma:congruencetransitive» H C G A N A h706 h719
  have h725 : EE C L A G := «lemma:congruencetransitive» C L G A A G h707 h720
  have h726 : EE H L N G := «cn:sumofparts» H C N A L G h724 h725 h259 h153
  have h727 : EE L D N A := «lemma:congruencetransitive» L D G A N A h710 h719
  have h728 : EE D M A G := «lemma:congruencetransitive» D M G A A G h711 h720
  have h729 : EE L M N G := «cn:sumofparts» L D N A M G h727 h728 h312 h153
  have h730 : EE M E N A := «lemma:congruencetransitive» M E G A N A h714 h719
  have h731 : EE E N A G := «lemma:congruencetransitive» E N G A A G h715 h720
  have h732 : EE M N N G := «cn:sumofparts» M E N A N G h730 h731 h365 h153
  have h733 : EE B G A G := h406
  have h734 : RR K a A := «lemma:8.2» A a K h73
  have h735 : CO K a G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h71))))
  have h736 : NE a G := («lemma:betweennotequal» K a G h71).1
  have h737 : NE G a := «lemma:inequalitysymmetric» a G h736
  have h738 : RR G a A := «lemma:collinearright» K a A G h734 h735 h737
  have h739 : NC G a A := «lemma:rightangleNC» G a A h738
  have h740 : NC a A G := («lemma:NCorder» G a A h739).2.1
  have h741 : CO A a B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h70))))
  have h742 : CO a A B := («lemma:collinearorder» A a B h741).1
  have h743 : A = A := «cn:equalityreflexive» A
  have h744 : CO a A A := Or.inr (Or.inr (Or.inl h743))
  have h745 : NC A B G := «lemma:NChelper» a A G A B h740 h744 h742 h374
  have h746 : NC G A B := («lemma:NCorder» A B G h745).2.2.1
  have h747 : TR G A B := h746
  have h748 : NC A G B := («lemma:NCorder» G A B h746).1
  have h749 : EA A G B A G B := «lemma:equalanglesreflexive» A G B h748
  have h750 : EA A G B A G B := «lemma:equalanglesreflexive» A G B h748
  have h751 : BE G A N := «axiom:betweennesssymmetry» N A G h153
  have h752 : NE G A := («lemma:betweennotequal» G A N h751).2.1
  have h753 : (BE G N A) ∨ (N = A) ∨ (BE G A N) := Or.inr (Or.inr (h151))
  have h754 : RA G A N := «lemma:ray4» G N A (Or.inr (Or.inr (h751))) h752
  have h755 : NE G B := («lemma:betweennotequal» G B H h206).2.1
  have h756 : (BE G H B) ∨ (H = B) ∨ (BE G B H) := Or.inr (Or.inr (h206))
  have h757 : RA G B H := «lemma:ray4» G H B (Or.inr (Or.inr (h206))) h755
  have h758 : EA A G B N G H := «lemma:equalangleshelper» A G B A G B N H h750 h754 h757
  have h759 : EA N G H A G B := «lemma:equalanglessymmetric» A G B N G H h758
  have h760 : EA N G H A G B := «lemma:equalanglestransitive» N G H A G B A G B h759 h750
  have h761 : RR K b B := «lemma:8.2» B b K h80
  have h762 : CO K b H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h78))))
  have h763 : NE b H := («lemma:betweennotequal» K b H h78).1
  have h764 : NE H b := «lemma:inequalitysymmetric» b H h763
  have h765 : RR H b B := «lemma:collinearright» K b B H h761 h762 h764
  have h766 : NC H b B := «lemma:rightangleNC» H b B h765
  have h767 : NC b B H := («lemma:NCorder» H b B h766).2.1
  have h768 : CO B b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h77))))
  have h769 : CO b B C := («lemma:collinearorder» B b C h768).1
  have h770 : B = B := «cn:equalityreflexive» B
  have h771 : CO b B B := Or.inr (Or.inr (Or.inl h770))
  have h772 : NC B C H := «lemma:NChelper» b B H B C h767 h771 h769 h413
  have h773 : NC H B C := («lemma:NCorder» B C H h772).2.2.1
  have h774 : TR H B C := h773
  have h775 : EE H B G A := h478.2.1
  have h776 : EE G A G B := («lemma:congruenceflip» A G B G h393).1
  have h777 : EE H C G B := «lemma:congruencetransitive» H C G A G B h706 h776
  have h778 : EE B C A B := h29
  have h779 : (EA B H C A G B) ∧ (EA C B H B A G) ∧ (EA H C B G B A) := «proposition:08» H B C G A B h774 h747 h775 h777 h778
  have h780 : EA B H C A G B := h779.1
  have h781 : NC B H C := («lemma:NCorder» H B C h773).1
  have h782 : EA B H C B H C := «lemma:equalanglesreflexive» B H C h781
  have h783 : BE H B G := «axiom:betweennesssymmetry» G B H h206
  have h784 : NE H B := («lemma:betweennotequal» H B G h783).2.1
  have h785 : (BE H G B) ∨ (G = B) ∨ (BE H B G) := Or.inr (Or.inr (h204))
  have h786 : RA H B G := «lemma:ray4» H G B (Or.inr (Or.inr (h783))) h784
  have h787 : NE H C := («lemma:betweennotequal» H C L h259).2.1
  have h788 : (BE H L C) ∨ (L = C) ∨ (BE H C L) := Or.inr (Or.inr (h259))
  have h789 : RA H C L := «lemma:ray4» H L C (Or.inr (Or.inr (h259))) h787
  have h790 : EA B H C G H L := «lemma:equalangleshelper» B H C B H C G L h782 h786 h789
  have h791 : EA G H L B H C := «lemma:equalanglessymmetric» B H C G H L h790
  have h792 : EA G H L A G B := «lemma:equalanglestransitive» G H L B H C A G B h791 h780
  have h793 : RR K c C := «lemma:8.2» C c K h87
  have h794 : CO K c L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h85))))
  have h795 : NE c L := («lemma:betweennotequal» K c L h85).1
  have h796 : NE L c := «lemma:inequalitysymmetric» c L h795
  have h797 : RR L c C := «lemma:collinearright» K c C L h793 h794 h796
  have h798 : NC L c C := «lemma:rightangleNC» L c C h797
  have h799 : NC c C L := («lemma:NCorder» L c C h798).2.1
  have h800 : CO C c D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h84))))
  have h801 : CO c C D := («lemma:collinearorder» C c D h800).1
  have h802 : C = C := «cn:equalityreflexive» C
  have h803 : CO c C C := Or.inr (Or.inr (Or.inl h802))
  have h804 : NC C D L := «lemma:NChelper» c C L C D h799 h803 h801 h486
  have h805 : NC L C D := («lemma:NCorder» C D L h804).2.2.1
  have h806 : TR L C D := h805
  have h807 : EE L C G A := h551.2.1
  have h808 : EE L D G B := «lemma:congruencetransitive» L D G A G B h710 h776
  have h809 : EE C D A B := h30
  have h810 : (EA C L D A G B) ∧ (EA D C L B A G) ∧ (EA L D C G B A) := «proposition:08» L C D G A B h806 h747 h807 h808 h809
  have h811 : EA C L D A G B := h810.1
  have h812 : NC C L D := («lemma:NCorder» L C D h805).1
  have h813 : EA C L D C L D := «lemma:equalanglesreflexive» C L D h812
  have h814 : BE L C H := «axiom:betweennesssymmetry» H C L h259
  have h815 : NE L C := («lemma:betweennotequal» L C H h814).2.1
  have h816 : (BE L H C) ∨ (H = C) ∨ (BE L C H) := Or.inr (Or.inr (h257))
  have h817 : RA L C H := «lemma:ray4» L H C (Or.inr (Or.inr (h814))) h815
  have h818 : NE L D := («lemma:betweennotequal» L D M h312).2.1
  have h819 : (BE L M D) ∨ (M = D) ∨ (BE L D M) := Or.inr (Or.inr (h312))
  have h820 : RA L D M := «lemma:ray4» L M D (Or.inr (Or.inr (h312))) h818
  have h821 : EA C L D H L M := «lemma:equalangleshelper» C L D C L D H M h813 h817 h820
  have h822 : EA H L M C L D := «lemma:equalanglessymmetric» C L D H L M h821
  have h823 : EA H L M A G B := «lemma:equalanglestransitive» H L M C L D A G B h822 h811
  have h824 : RR K d D := «lemma:8.2» D d K h94
  have h825 : CO K d M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h92))))
  have h826 : NE d M := («lemma:betweennotequal» K d M h92).1
  have h827 : NE M d := «lemma:inequalitysymmetric» d M h826
  have h828 : RR M d D := «lemma:collinearright» K d D M h824 h825 h827
  have h829 : NC M d D := «lemma:rightangleNC» M d D h828
  have h830 : NC d D M := («lemma:NCorder» M d D h829).2.1
  have h831 : CO D d E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h91))))
  have h832 : CO d D E := («lemma:collinearorder» D d E h831).1
  have h833 : D = D := «cn:equalityreflexive» D
  have h834 : CO d D D := Or.inr (Or.inr (Or.inl h833))
  have h835 : NC D E M := «lemma:NChelper» d D M D E h830 h834 h832 h559
  have h836 : NC M D E := («lemma:NCorder» D E M h835).2.2.1
  have h837 : TR M D E := h836
  have h838 : EE M D G A := h624.2.1
  have h839 : EE M E G B := «lemma:congruencetransitive» M E G A G B h714 h776
  have h840 : EE D E A B := h31
  have h841 : (EA D M E A G B) ∧ (EA E D M B A G) ∧ (EA M E D G B A) := «proposition:08» M D E G A B h837 h747 h838 h839 h840
  have h842 : EA D M E A G B := h841.1
  have h843 : NC D M E := («lemma:NCorder» M D E h836).1
  have h844 : EA D M E D M E := «lemma:equalanglesreflexive» D M E h843
  have h845 : BE M D L := «axiom:betweennesssymmetry» L D M h312
  have h846 : NE M D := («lemma:betweennotequal» M D L h845).2.1
  have h847 : (BE M L D) ∨ (L = D) ∨ (BE M D L) := Or.inr (Or.inr (h310))
  have h848 : RA M D L := «lemma:ray4» M L D (Or.inr (Or.inr (h845))) h846
  have h849 : NE M E := («lemma:betweennotequal» M E N h365).2.1
  have h850 : (BE M N E) ∨ (N = E) ∨ (BE M E N) := Or.inr (Or.inr (h365))
  have h851 : RA M E N := «lemma:ray4» M N E (Or.inr (Or.inr (h365))) h849
  have h852 : EA D M E L M N := «lemma:equalangleshelper» D M E D M E L N h844 h848 h851
  have h853 : EA L M N D M E := «lemma:equalanglessymmetric» D M E L M N h852
  have h854 : EA L M N A G B := «lemma:equalanglestransitive» L M N D M E A G B h853 h842
  have h855 : RR K e E := «lemma:8.2» E e K h101
  have h856 : CO K e N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h99))))
  have h857 : NE e N := («lemma:betweennotequal» K e N h99).1
  have h858 : NE N e := «lemma:inequalitysymmetric» e N h857
  have h859 : RR N e E := «lemma:collinearright» K e E N h855 h856 h858
  have h860 : NC N e E := «lemma:rightangleNC» N e E h859
  have h861 : NC e E N := («lemma:NCorder» N e E h860).2.1
  have h862 : CO E e A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h98))))
  have h863 : CO e E A := («lemma:collinearorder» E e A h862).1
  have h864 : E = E := «cn:equalityreflexive» E
  have h865 : CO e E E := Or.inr (Or.inr (Or.inl h864))
  have h866 : NC E A N := «lemma:NChelper» e E N E A h861 h865 h863 h632
  have h867 : NC N E A := («lemma:NCorder» E A N h866).2.2.1
  have h868 : TR N E A := h867
  have h869 : EE N E G A := h697.2.1
  have h870 : EE N A G B := «lemma:congruencetransitive» N A G A G B h718 h776
  have h871 : EE E A A B := h32
  have h872 : (EA E N A A G B) ∧ (EA A E N B A G) ∧ (EA N A E G B A) := «proposition:08» N E A G A B h868 h747 h869 h870 h871
  have h873 : EA E N A A G B := h872.1
  have h874 : NC E N A := («lemma:NCorder» N E A h867).1
  have h875 : EA E N A E N A := «lemma:equalanglesreflexive» E N A h874
  have h876 : BE N E M := «axiom:betweennesssymmetry» M E N h365
  have h877 : NE N E := («lemma:betweennotequal» N E M h876).2.1
  have h878 : (BE N M E) ∨ (M = E) ∨ (BE N E M) := Or.inr (Or.inr (h363))
  have h879 : RA N E M := «lemma:ray4» N M E (Or.inr (Or.inr (h876))) h877
  have h880 : NE N A := («lemma:betweennotequal» N A G h153).2.1
  have h881 : (BE N G A) ∨ (G = A) ∨ (BE N A G) := Or.inr (Or.inr (h153))
  have h882 : RA N A G := «lemma:ray4» N G A (Or.inr (Or.inr (h153))) h880
  have h883 : EA E N A M N G := «lemma:equalangleshelper» E N A E N A M G h875 h879 h882
  have h884 : EA M N G E N A := «lemma:equalanglessymmetric» E N A M N G h883
  have h885 : EA M N G A G B := «lemma:equalanglestransitive» M N G E N A A G B h884 h873
  have h886 : EE G H N G := h723
  have h887 : EE N G G H := «lemma:congruencesymmetric» G H N G h886
  have h888 : EE H L N G := h726
  have h889 : EE N G H L := «lemma:congruencesymmetric» H L N G h888
  have h890 : EE G H H L := «lemma:congruencetransitive» G H N G H L h886 h889
  have h891 : EE L M N G := h729
  have h892 : EE N G L M := «lemma:congruencesymmetric» L M N G h891
  have h893 : EE H L L M := «lemma:congruencetransitive» H L N G L M h888 h892
  have h894 : EE M N N G := h732
  have h895 : EE N G M N := «lemma:congruencesymmetric» M N N G h894
  have h896 : EE L M M N := «lemma:congruencetransitive» L M N G M N h891 h895
  have h897 : EA G H L A G B := h792
  have h898 : EA A G B G H L := «lemma:equalanglessymmetric» G H L A G B h897
  have h899 : EA N G H G H L := «lemma:equalanglestransitive» N G H A G B G H L h760 h898
  have h900 : EA H L M A G B := h823
  have h901 : EA A G B H L M := «lemma:equalanglessymmetric» H L M A G B h900
  have h902 : EA G H L H L M := «lemma:equalanglestransitive» G H L A G B H L M h897 h901
  have h903 : EA L M N A G B := h854
  have h904 : EA A G B L M N := «lemma:equalanglessymmetric» L M N A G B h903
  have h905 : EA H L M L M N := «lemma:equalanglestransitive» H L M A G B L M N h900 h904
  have h906 : EA M N G A G B := h885
  have h907 : EA A G B M N G := «lemma:equalanglessymmetric» M N G A G B h906
  have h908 : EA L M N M N G := «lemma:equalanglestransitive» L M N A G B M N G h903 h907
  have h909 : (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (TA N G J A) ∧ (TA G H J B) ∧ (TA H L J C) ∧ (TA L M J D) ∧ (TA M N J E) ∧ (BE N A G) ∧ (BE G B H) ∧ (BE H C L) ∧ (BE L D M) ∧ (BE M E N) ∧ (EE N G G H) ∧ (EE G H H L) ∧ (EE H L L M) ∧ (EE L M M N) ∧ (EA N G H G H L) ∧ (EA G H L H L M) ∧ (EA H L M L M N) ∧ (EA L M N M N G) := ⟨h4, h5, h6, h7, h154, h207, h260, h313, h366, h153, h206, h259, h312, h365, h887, h890, h893, h896, h899, h902, h905, h908⟩
  exact ⟨B, C, D, E, G, H, L, M, N, h909⟩

end Euclid
