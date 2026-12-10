import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_III_02converse
import EuclidLean.L_III_20D
import EuclidLean.L_III_31A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_acuteplusacute
import EuclidLean.L_angleaddition
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_halfangleisacute
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements2
import EuclidLean.L_twosides
import EuclidLean.Prop04
import EuclidLean.Prop10
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.26B» (J G P Q M H A B C K D E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : ON K J) (h7 : ON D M) (h8 : ON E M) (h9 : ON F M) (h10 : ON L M) (h11 : OS A B C K) (h12 : OS D E F L) (h13 : EA B A C E D F) :
    ES B K C E L F := by
  have h14 : NC E D F := «lemma:equalanglesNC» B A C E D F h13
  have h15 : EA E D F B A C := «lemma:equalanglessymmetric» B A C E D F h13
  have h16 : NC B A C := «lemma:equalanglesNC» E D F B A C h15
  have h17 : NE B A := («lemma:NCdistinct» B A C h16).1
  have h18 : NE A C := («lemma:NCdistinct» B A C h16).2.1
  have h19 : NE B C := («lemma:NCdistinct» B A C h16).2.2.1
  have h20 : NE E D := («lemma:NCdistinct» E D F h14).1
  have h21 : NE D F := («lemma:NCdistinct» E D F h14).2.1
  have h22 : NE E F := («lemma:NCdistinct» E D F h14).2.2.1
  have h23 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h4
  have h24 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h8
  have h25 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h4
  have h26 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h5
  have h27 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h8
  have h28 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h9
  have h29 : NE P Q := «axiom:nocollapse» H E P Q h24 h27
  have h30 : EE P Q H E := «lemma:congruencesymmetric» H E P Q h27
  have h31 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h25 h30
  have h32 : EE P Q H F := «lemma:congruencesymmetric» H F P Q h28
  have h33 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h26 h32
  have h34 : NE A B := «lemma:inequalitysymmetric» B A h17
  have h35 : NE D E := «lemma:inequalitysymmetric» E D h20
  have h36 : OS K B C A := «lemma:oppositesidesymmetric» A B C K h11
  obtain ⟨q, h37⟩ := id h36
  have h38 : NC B C K := h37.2.2
  have h39 : NE K B := («lemma:NCdistinct» B C K h38).2.2.2.2.2
  have h40 : NE K C := («lemma:NCdistinct» B C K h38).2.2.2.2.1
  have h41 : OS L E F D := «lemma:oppositesidesymmetric» D E F L h12
  obtain ⟨p, h42⟩ := id h41
  have h43 : NC E F L := h42.2.2
  have h44 : NE L E := («lemma:NCdistinct» E F L h43).2.2.2.2.2
  have h45 : NE L F := («lemma:NCdistinct» E F L h43).2.2.2.2.1
  obtain ⟨X, h46⟩ := id h11
  have h47 : BE A X K := h46.1
  have h48 : CO B C X := h46.2.1
  have h49 : NC B C A := h46.2.2
  have h50 : IC X J := «proposition:III.02» J G P Q A K X h1 h3 h6 h47
  have h51 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h29 h4 h5 h19 h48 h50
  have h52 : CR B C A K := ⟨X, h51, h47⟩
  have h53 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h4 h3 h5 h6 h52 h17 h18
  obtain ⟨Y, h54⟩ := id h12
  have h55 : BE D Y L := h54.1
  have h56 : CO E F Y := h54.2.1
  have h57 : NC E F D := h54.2.2
  have h58 : IC Y M := «proposition:III.02» M H P Q D L Y h2 h7 h10 h55
  have h59 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h29 h8 h9 h22 h56 h58
  have h60 : CR E F D L := ⟨Y, h59, h55⟩
  have h61 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h8 h7 h9 h10 h60 h20 h21
  have h62 : EA B K C E L F := («lemma:supplements2» B A C B K C E D F E L F h53 h13 h61).1
  have h63 : NC E L F := «lemma:equalanglesNC» B K C E L F h62
  have h64 : EA E L F B K C := «lemma:equalanglessymmetric» B K C E L F h62
  have h65 : NC B K C := «lemma:equalanglesNC» E L F B K C h64
  have h128 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := by
    have hor : (CO B C G) ∨ (¬(CO B C G)) := Classical.byCases (fun h : CO B C G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h67 | h74
    · have h68 : G = G := «cn:equalityreflexive» G
      have h69 : (G = G) ∨ (LT G G P Q) := Or.inl h68
      have h70 : IC G J := ⟨G, P, Q, h1, Or.inl h68⟩
      have h71 : BE B G C := «lemma:III.02converse» J G P Q B C G h1 h29 h4 h5 h19 h67 h70
      have h72 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := Or.inr (Or.inr (h71))
      exact h72
    · have h77 : NC B C G := by
        have hf : (CO B C G) → False := by
          intro h75
          have h76 : ¬(CO B C G) := h74
          exact h76 h75
        exact nc_of_not_co hf
      have h78 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h3
      have h79 : (SS G A B C) ∨ (OS G B C A) := «lemma:twosides» B C G A h19 h78 h77 h49
      have h126 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := by
        rcases h79 with h81 | h85
        · have h82 : DA B G C B A C := «lemma:III.20D» J G P Q A B C h1 h3 h4 h5 h81
          have h83 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := Or.inl h82
          exact h83
        · obtain ⟨N, h86⟩ := «proposition:10» B C h19
          have h87 : BE B N C := h86.1
          have h88 : IC N J := «proposition:III.02» J G P Q B C N h1 h4 h5 h87
          have h89 : B = B := «cn:equalityreflexive» B
          have h90 : CO B C B := Or.inr (Or.inl h89)
          have h91 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h87))))
          have h92 : CO B C N := («lemma:collinearorder» B N C h91).2.2.2.1
          have h93 : NE B N := («lemma:betweennotequal» B N C h87).2.1
          have h94 : NC B N G := «lemma:NChelper» B C G B N h77 h90 h92 h93
          have h95 : NE N G := («lemma:NCdistinct» B N G h94).2.1
          have h96 : NE G N := «lemma:inequalitysymmetric» N G h95
          obtain ⟨Z, h97⟩ := «lemma:extension» G N G N h96 h96
          have h98 : BE G N Z := h97.1
          have h99 : NE N Z := («lemma:betweennotequal» G N Z h98).1
          have h100 : NE Z N := «lemma:inequalitysymmetric» N Z h99
          obtain ⟨I, V, h101⟩ := «postulate:line-circle» J G P Q N Z h1 h88 h100
          have h102 : BE Z N V := h101.2.1
          have h103 : ON V J := h101.2.2.2.1
          have h104 : BE Z N G := «axiom:betweennesssymmetry» G N Z h98
          have h105 : RA N G V := ⟨Z, h102, h104⟩
          have h106 : SS G G B C := «lemma:samesidereflexive» B C G h77
          have h107 : SS G V B C := «lemma:sameside2» G G B C N V h106 h91 h105
          have h108 : DA B G C B V C := «lemma:III.20D» J G P Q V B C h1 h103 h4 h5 h107
          have h109 : SS V G B C := («lemma:samesidesymmetric» G V B C h107).1
          have h110 : OS V B C A := «lemma:planeseparation» V G B C A h109 h85
          have h111 : OS A B C V := «lemma:oppositesidesymmetric» V B C A h110
          obtain ⟨R, h112⟩ := id h111
          have h113 : BE A R V := h112.1
          have h114 : CO B C R := h112.2.1
          have h115 : IC R J := «proposition:III.02» J G P Q A V R h1 h3 h103 h113
          have h116 : BE B R C := «lemma:III.02converse» J G P Q B C R h1 h29 h4 h5 h19 h114 h115
          have h117 : CR B C A V := ⟨R, h116, h113⟩
          have h118 : RT B A C B V C := «proposition:III.22» J G P Q B A C V h1 h4 h3 h5 h103 h117 h17 h18
          have h119 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h16
          have h120 : EA B V C B K C := («lemma:supplements2» B A C B V C B A C B K C h118 h119 h53).1
          have h121 : AS B V C B V C B G C := «lemma:doublesum2» B G C B V C h108
          have h122 : AS B K C B K C B G C := «lemma:anglesumrespectscongruence» B V C B V C B G C B K C B K C h121 h120 h120
          have h123 : DA B G C B K C := «lemma:doublesum» B K C B G C h122
          have h124 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := Or.inr (Or.inl h123)
          exact h124
      exact h126
  have h191 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := by
    have hor : (CO E F H) ∨ (¬(CO E F H)) := Classical.byCases (fun h : CO E F H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h130 | h137
    · have h131 : H = H := «cn:equalityreflexive» H
      have h132 : (H = H) ∨ (LT H H P Q) := Or.inl h131
      have h133 : IC H M := ⟨H, P, Q, h2, Or.inl h131⟩
      have h134 : BE E H F := «lemma:III.02converse» M H P Q E F H h2 h29 h8 h9 h22 h130 h133
      have h135 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := Or.inr (Or.inr (h134))
      exact h135
    · have h140 : NC E F H := by
        have hf : (CO E F H) → False := by
          intro h138
          have h139 : ¬(CO E F H) := h137
          exact h139 h138
        exact nc_of_not_co hf
      have h141 : NE H D := «lemma:centernotoncircle» M H P Q D h2 h7
      have h142 : (SS H D E F) ∨ (OS H E F D) := «lemma:twosides» E F H D h22 h141 h140 h57
      have h189 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := by
        rcases h142 with h144 | h148
        · have h145 : DA E H F E D F := «lemma:III.20D» M H P Q D E F h2 h7 h8 h9 h144
          have h146 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := Or.inl h145
          exact h146
        · obtain ⟨S, h149⟩ := «proposition:10» E F h22
          have h150 : BE E S F := h149.1
          have h151 : IC S M := «proposition:III.02» M H P Q E F S h2 h8 h9 h150
          have h152 : E = E := «cn:equalityreflexive» E
          have h153 : CO E F E := Or.inr (Or.inl h152)
          have h154 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h150))))
          have h155 : CO E F S := («lemma:collinearorder» E S F h154).2.2.2.1
          have h156 : NE E S := («lemma:betweennotequal» E S F h150).2.1
          have h157 : NC E S H := «lemma:NChelper» E F H E S h140 h153 h155 h156
          have h158 : NE S H := («lemma:NCdistinct» E S H h157).2.1
          have h159 : NE H S := «lemma:inequalitysymmetric» S H h158
          obtain ⟨T, h160⟩ := «lemma:extension» H S H S h159 h159
          have h161 : BE H S T := h160.1
          have h162 : NE S T := («lemma:betweennotequal» H S T h161).1
          have h163 : NE T S := «lemma:inequalitysymmetric» S T h162
          obtain ⟨U, W, h164⟩ := «postulate:line-circle» M H P Q S T h2 h151 h163
          have h165 : BE T S W := h164.2.1
          have h166 : ON W M := h164.2.2.2.1
          have h167 : BE T S H := «axiom:betweennesssymmetry» H S T h161
          have h168 : RA S H W := ⟨T, h165, h167⟩
          have h169 : SS H H E F := «lemma:samesidereflexive» E F H h140
          have h170 : SS H W E F := «lemma:sameside2» H H E F S W h169 h154 h168
          have h171 : DA E H F E W F := «lemma:III.20D» M H P Q W E F h2 h166 h8 h9 h170
          have h172 : SS W H E F := («lemma:samesidesymmetric» H W E F h170).1
          have h173 : OS W E F D := «lemma:planeseparation» W H E F D h172 h148
          have h174 : OS D E F W := «lemma:oppositesidesymmetric» W E F D h173
          obtain ⟨O, h175⟩ := id h174
          have h176 : BE D O W := h175.1
          have h177 : CO E F O := h175.2.1
          have h178 : IC O M := «proposition:III.02» M H P Q D W O h2 h7 h166 h176
          have h179 : BE E O F := «lemma:III.02converse» M H P Q E F O h2 h29 h8 h9 h22 h177 h178
          have h180 : CR E F D W := ⟨O, h179, h176⟩
          have h181 : RT E D F E W F := «proposition:III.22» M H P Q E D F W h2 h8 h7 h9 h166 h180 h20 h21
          have h182 : EA E D F E D F := «lemma:equalanglesreflexive» E D F h14
          have h183 : EA E W F E L F := («lemma:supplements2» E D F E W F E D F E L F h181 h182 h61).1
          have h184 : AS E W F E W F E H F := «lemma:doublesum2» E H F E W F h171
          have h185 : AS E L F E L F E H F := «lemma:anglesumrespectscongruence» E W F E W F E H F E L F E L F h184 h183 h183
          have h186 : DA E H F E L F := «lemma:doublesum» E L F E H F h185
          have h187 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := Or.inr (Or.inl h186)
          exact h187
      exact h189
  have h335 : EE B C E F := by
    rcases h128 with h193 | h240 | h289
    · have h238 : EE B C E F := by
        rcases h191 with h195 | h201 | h219
        · have h196 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h193
          have h197 : AS E D F E D F E H F := «lemma:doublesum2» E H F E D F h195
          have h198 : EA B G C E H F := «lemma:angleaddition» B A C B A C B G C E D F E D F E H F h196 h13 h13 h197
          have h199 : EE B C E F := («proposition:04» G B H E C F h31 h33 h198).1
          exact h199
        · have h217 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h202
              have h203 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h193
              have h204 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h16
              have h205 : AC B A C := «lemma:halfangleisacute» B A C B A C B G C h203 h204
              obtain ⟨s, t, u, h206⟩ := id h205
              have h207 : RR s t u := h206.1
              have h208 : AO B A C s t u := h206.2
              have h209 : AO E D F s t u := «lemma:angleorderrespectscongruence2» B A C s t u E D F h208 h15
              have h210 : AC E D F := ⟨s, t, u, h207, h209⟩
              have h211 : AS E L F E L F E H F := «lemma:doublesum2» E H F E L F h201
              have h212 : EA E L F E L F := «lemma:equalanglesreflexive» E L F h63
              have h213 : AC E L F := «lemma:halfangleisacute» E L F E L F E H F h211 h212
              obtain ⟨x, y, z, h214⟩ := «lemma:acuteplusacute» E D F E L F h210 h213
              have h215 : AO E L F E L F := «lemma:fivehelper» E D F E L F x y z E L F h214 h61
              have h216 : ¬(AO E L F E L F) := «lemma:angletrichotomy» E L F E L F h215
              exact h216 h215
            exact Classical.byContradiction hf
          exact h217
        · have h236 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h220
              have h221 : AS B A C B A C B G C := «lemma:doublesum2» B G C B A C h193
              have h222 : EA B A C B A C := «lemma:equalanglesreflexive» B A C h16
              have h223 : AC B A C := «lemma:halfangleisacute» B A C B A C B G C h221 h222
              obtain ⟨s, t, u, h224⟩ := id h223
              have h225 : RR s t u := h224.1
              have h226 : AO B A C s t u := h224.2
              have h227 : AO E D F s t u := «lemma:angleorderrespectscongruence2» B A C s t u E D F h226 h15
              have h228 : AC E D F := ⟨s, t, u, h225, h227⟩
              have h229 : RR E D F := «lemma:III.31A» M H P Q D E F h2 h7 h8 h9 h219 h35 h21
              obtain ⟨g, h, i, h230⟩ := id h228
              have h231 : RR g h i := h230.1
              have h232 : AO E D F g h i := h230.2
              have h233 : EA E D F g h i := «lemma:Euclid4» E D F g h i h229 h231
              have h234 : AO E D F E D F := «lemma:angleorderrespectscongruence» E D F g h i E D F h232 h233
              have h235 : ¬(AO E D F E D F) := «lemma:angletrichotomy» E D F E D F h234
              exact h235 h234
            exact Classical.byContradiction hf
          exact h236
      exact h238
    · have h287 : EE B C E F := by
        rcases h191 with h242 | h261 | h267
        · have h259 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h243
              have h244 : AS B K C B K C B G C := «lemma:doublesum2» B G C B K C h240
              have h245 : EA B K C B K C := «lemma:equalanglesreflexive» B K C h65
              have h246 : AC B K C := «lemma:halfangleisacute» B K C B K C B G C h244 h245
              have h247 : EA E L F B K C := «lemma:equalanglessymmetric» B K C E L F h62
              obtain ⟨s, t, u, h248⟩ := id h246
              have h249 : RR s t u := h248.1
              have h250 : AO B K C s t u := h248.2
              have h251 : AO E L F s t u := «lemma:angleorderrespectscongruence2» B K C s t u E L F h250 h247
              have h252 : AC E L F := ⟨s, t, u, h249, h251⟩
              have h253 : AS E D F E D F E H F := «lemma:doublesum2» E H F E D F h242
              have h254 : EA E D F E D F := «lemma:equalanglesreflexive» E D F h14
              have h255 : AC E D F := «lemma:halfangleisacute» E D F E D F E H F h253 h254
              obtain ⟨x, y, z, h256⟩ := «lemma:acuteplusacute» E D F E L F h255 h252
              have h257 : AO E L F E L F := «lemma:fivehelper» E D F E L F x y z E L F h256 h61
              have h258 : ¬(AO E L F E L F) := «lemma:angletrichotomy» E L F E L F h257
              exact h258 h257
            exact Classical.byContradiction hf
          exact h259
        · have h262 : AS B K C B K C B G C := «lemma:doublesum2» B G C B K C h240
          have h263 : AS E L F E L F E H F := «lemma:doublesum2» E H F E L F h261
          have h264 : EA B G C E H F := «lemma:angleaddition» B K C B K C B G C E L F E L F E H F h262 h62 h62 h263
          have h265 : EE B C E F := («proposition:04» G B H E C F h31 h33 h264).1
          exact h265
        · have h285 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h268
              have h269 : AS B K C B K C B G C := «lemma:doublesum2» B G C B K C h240
              have h270 : EA B K C B K C := «lemma:equalanglesreflexive» B K C h65
              have h271 : AC B K C := «lemma:halfangleisacute» B K C B K C B G C h269 h270
              have h272 : EA E L F B K C := «lemma:equalanglessymmetric» B K C E L F h62
              obtain ⟨s, t, u, h273⟩ := id h271
              have h274 : RR s t u := h273.1
              have h275 : AO B K C s t u := h273.2
              have h276 : AO E L F s t u := «lemma:angleorderrespectscongruence2» B K C s t u E L F h275 h272
              have h277 : AC E L F := ⟨s, t, u, h274, h276⟩
              have h278 : RR E L F := «lemma:III.31A» M H P Q L E F h2 h10 h8 h9 h267 h44 h45
              obtain ⟨g, h, i, h279⟩ := id h277
              have h280 : RR g h i := h279.1
              have h281 : AO E L F g h i := h279.2
              have h282 : EA E L F g h i := «lemma:Euclid4» E L F g h i h278 h280
              have h283 : AO E L F E L F := «lemma:angleorderrespectscongruence» E L F g h i E L F h281 h282
              have h284 : ¬(AO E L F E L F) := «lemma:angletrichotomy» E L F E L F h283
              exact h284 h283
            exact Classical.byContradiction hf
          exact h285
      exact h287
    · have h333 : EE B C E F := by
        rcases h191 with h291 | h310 | h329
        · have h308 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h292
              have h293 : AS E D F E D F E H F := «lemma:doublesum2» E H F E D F h291
              have h294 : EA E D F E D F := «lemma:equalanglesreflexive» E D F h14
              have h295 : AC E D F := «lemma:halfangleisacute» E D F E D F E H F h293 h294
              obtain ⟨s, t, u, h296⟩ := id h295
              have h297 : RR s t u := h296.1
              have h298 : AO E D F s t u := h296.2
              have h299 : AO B A C s t u := «lemma:angleorderrespectscongruence2» E D F s t u B A C h298 h13
              have h300 : AC B A C := ⟨s, t, u, h297, h299⟩
              have h301 : RR B A C := «lemma:III.31A» J G P Q A B C h1 h3 h4 h5 h289 h34 h18
              obtain ⟨g, h, i, h302⟩ := id h300
              have h303 : RR g h i := h302.1
              have h304 : AO B A C g h i := h302.2
              have h305 : EA B A C g h i := «lemma:Euclid4» B A C g h i h301 h303
              have h306 : AO B A C B A C := «lemma:angleorderrespectscongruence» B A C g h i B A C h304 h305
              have h307 : ¬(AO B A C B A C) := «lemma:angletrichotomy» B A C B A C h306
              exact h307 h306
            exact Classical.byContradiction hf
          exact h308
        · have h327 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h311
              have h312 : AS E L F E L F E H F := «lemma:doublesum2» E H F E L F h310
              have h313 : EA E L F E L F := «lemma:equalanglesreflexive» E L F h63
              have h314 : AC E L F := «lemma:halfangleisacute» E L F E L F E H F h312 h313
              obtain ⟨s, t, u, h315⟩ := id h314
              have h316 : RR s t u := h315.1
              have h317 : AO E L F s t u := h315.2
              have h318 : AO B K C s t u := «lemma:angleorderrespectscongruence2» E L F s t u B K C h317 h62
              have h319 : AC B K C := ⟨s, t, u, h316, h318⟩
              have h320 : RR B K C := «lemma:III.31A» J G P Q K B C h1 h6 h4 h5 h289 h39 h40
              obtain ⟨g, h, i, h321⟩ := id h319
              have h322 : RR g h i := h321.1
              have h323 : AO B K C g h i := h321.2
              have h324 : EA B K C g h i := «lemma:Euclid4» B K C g h i h320 h322
              have h325 : AO B K C B K C := «lemma:angleorderrespectscongruence» B K C g h i B K C h323 h324
              have h326 : ¬(AO B K C B K C) := «lemma:angletrichotomy» B K C B K C h325
              exact h326 h325
            exact Classical.byContradiction hf
          exact h327
        · have h330 : EE B G E H := («lemma:congruenceflip» G B H E h31).1
          have h331 : EE B C E F := «cn:sumofparts» B G E H C F h330 h33 h289 h329
          exact h331
      exact h333
  have h336 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h337 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h4, h6, h5, h2, h8, h10, h9, h336, h335, h62⟩
  exact h337

end Euclid
