import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_20D
import EuclidAuto.L_III_31A
import EuclidAuto.L_NChelper
import EuclidAuto.L_acuteplusacute
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_halfangleisacute
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_supplements2
import EuclidAuto.L_twosides
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.26B» (J G P Q M H A B C K D E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : ON K J) (h7 : ON D M) (h8 : ON E M) (h9 : ON F M) (h10 : ON L M) (h11 : OS A B C K) (h12 : OS D E F L) (h13 : EA B A C E D F) :
    ES B K C E L F := by
  have h14 : NC E D F := «lemma:equalanglesNC» B A C E D F h13
  have h16 : NC B A C := «lemma:equalanglesNC» E D F B A C (by bk)
  have h23 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h4
  have h24 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h8
  have h25 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h4
  have h26 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h5
  have h27 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h8
  have h28 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h9
  have h29 : NE P Q := «axiom:nocollapse» H E P Q h24 h27
  have h31 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h25 (by bk)
  have h33 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h26 (by bk)
  have h36 : OS K B C A := «lemma:oppositesidesymmetric» A B C K h11
  obtain ⟨q, h37⟩ := id h36
  have h41 : OS L E F D := «lemma:oppositesidesymmetric» D E F L h12
  obtain ⟨p, h42⟩ := id h41
  obtain ⟨X, h46⟩ := id h11
  have h50 : IC X J := «proposition:III.02» J G P Q A K X h1 h3 h6 (by bk)
  have h51 : BE B X C := «lemma:III.02converse» J G P Q B C X h1 h29 h4 h5 (by bk) (by bk) h50
  have h52 : CR B C A K := ⟨X, h51, (show BE A X K by bk)⟩
  have h53 : RT B A C B K C := «proposition:III.22» J G P Q B A C K h1 h4 h3 h5 h6 h52 (by bk) (by bk)
  obtain ⟨Y, h54⟩ := id h12
  have h58 : IC Y M := «proposition:III.02» M H P Q D L Y h2 h7 h10 (by bk)
  have h59 : BE E Y F := «lemma:III.02converse» M H P Q E F Y h2 h29 h8 h9 (by bk) (by bk) h58
  have h60 : CR E F D L := ⟨Y, h59, (show BE D Y L by bk)⟩
  have h61 : RT E D F E L F := «proposition:III.22» M H P Q E D F L h2 h8 h7 h9 h10 h60 (by bk) (by bk)
  have h62 : EA B K C E L F := («lemma:supplements2» B A C B K C E D F E L F h53 h13 h61).1
  have h63 : NC E L F := «lemma:equalanglesNC» B K C E L F h62
  have h65 : NC B K C := «lemma:equalanglesNC» E L F B K C (by bk)
  have h128 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := by
    have hor : (CO B C G) ∨ (¬(CO B C G)) := Classical.byCases (fun h : CO B C G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h67 | h74
    · have h70 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
      have h71 : BE B G C := «lemma:III.02converse» J G P Q B C G h1 h29 h4 h5 (by bk) h67 h70
      exact (show (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) by bk)
    · have h77 : NC B C G := by
        have hf : (CO B C G) → False := by
          intro h75
          exact (show ¬(CO B C G) by bk) h75
        exact nc_of_not_co hf
      have h78 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h3
      have h79 : (SS G A B C) ∨ (OS G B C A) := «lemma:twosides» B C G A (by bk) h78 h77 (by bk)
      have h126 : (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) := by
        rcases h79 with h81 | h85
        · have h82 : DA B G C B A C := «lemma:III.20D» J G P Q A B C h1 h3 h4 h5 h81
          exact (show (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) by bk)
        · obtain ⟨N, h86⟩ := «proposition:10» B C (by bk)
          have h88 : IC N J := «proposition:III.02» J G P Q B C N h1 h4 h5 (by bk)
          have h90 : CO B C B := Or.inr (Or.inl (show B = B by bk))
          have h91 : CO B N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B N C by bk)))))
          have h94 : NC B N G := «lemma:NChelper» B C G B N h77 h90 (by bk) (by bk)
          obtain ⟨Z, h97⟩ := «lemma:extension» G N G N (by bk) (by bk)
          obtain ⟨I, V, h101⟩ := «postulate:line-circle» J G P Q N Z h1 h88 (by bk)
          have h105 : RA N G V := ⟨Z, (show BE Z N V by bk), (show BE Z N G by bk)⟩
          have h106 : SS G G B C := «lemma:samesidereflexive» B C G h77
          have h107 : SS G V B C := «lemma:sameside2» G G B C N V h106 h91 h105
          have h108 : DA B G C B V C := «lemma:III.20D» J G P Q V B C h1 (by bk) h4 h5 h107
          have h110 : OS V B C A := «lemma:planeseparation» V G B C A (by bk) h85
          have h111 : OS A B C V := «lemma:oppositesidesymmetric» V B C A h110
          obtain ⟨R, h112⟩ := id h111
          have h115 : IC R J := «proposition:III.02» J G P Q A V R h1 h3 (by bk) (by bk)
          have h116 : BE B R C := «lemma:III.02converse» J G P Q B C R h1 h29 h4 h5 (by bk) (by bk) h115
          have h117 : CR B C A V := ⟨R, h116, (show BE A R V by bk)⟩
          have h118 : RT B A C B V C := «proposition:III.22» J G P Q B A C V h1 h4 h3 h5 (by bk) h117 (by bk) (by bk)
          have h120 : EA B V C B K C := («lemma:supplements2» B A C B V C B A C B K C h118 (by bk) h53).1
          have h121 : AS B V C B V C B G C := «lemma:doublesum2» B G C B V C h108
          have h122 : AS B K C B K C B G C := «lemma:anglesumrespectscongruence» B V C B V C B G C B K C B K C h121 h120 h120
          have h123 : DA B G C B K C := «lemma:doublesum» B K C B G C h122
          exact (show (DA B G C B A C) ∨ (DA B G C B K C) ∨ (BE B G C) by bk)
      exact h126
  have h191 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := by
    have hor : (CO E F H) ∨ (¬(CO E F H)) := Classical.byCases (fun h : CO E F H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h130 | h137
    · have h133 : IC H M := ⟨H, P, Q, h2, Or.inl (show H = H by bk)⟩
      have h134 : BE E H F := «lemma:III.02converse» M H P Q E F H h2 h29 h8 h9 (by bk) h130 h133
      exact (show (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) by bk)
    · have h140 : NC E F H := by
        have hf : (CO E F H) → False := by
          intro h138
          exact (show ¬(CO E F H) by bk) h138
        exact nc_of_not_co hf
      have h141 : NE H D := «lemma:centernotoncircle» M H P Q D h2 h7
      have h142 : (SS H D E F) ∨ (OS H E F D) := «lemma:twosides» E F H D (by bk) h141 h140 (by bk)
      have h189 : (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) := by
        rcases h142 with h144 | h148
        · have h145 : DA E H F E D F := «lemma:III.20D» M H P Q D E F h2 h7 h8 h9 h144
          exact (show (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) by bk)
        · obtain ⟨S, h149⟩ := «proposition:10» E F (by bk)
          have h151 : IC S M := «proposition:III.02» M H P Q E F S h2 h8 h9 (by bk)
          have h153 : CO E F E := Or.inr (Or.inl (show E = E by bk))
          have h154 : CO E S F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E S F by bk)))))
          have h157 : NC E S H := «lemma:NChelper» E F H E S h140 h153 (by bk) (by bk)
          obtain ⟨T, h160⟩ := «lemma:extension» H S H S (by bk) (by bk)
          obtain ⟨U, W, h164⟩ := «postulate:line-circle» M H P Q S T h2 h151 (by bk)
          have h168 : RA S H W := ⟨T, (show BE T S W by bk), (show BE T S H by bk)⟩
          have h169 : SS H H E F := «lemma:samesidereflexive» E F H h140
          have h170 : SS H W E F := «lemma:sameside2» H H E F S W h169 h154 h168
          have h171 : DA E H F E W F := «lemma:III.20D» M H P Q W E F h2 (by bk) h8 h9 h170
          have h173 : OS W E F D := «lemma:planeseparation» W H E F D (by bk) h148
          have h174 : OS D E F W := «lemma:oppositesidesymmetric» W E F D h173
          obtain ⟨O, h175⟩ := id h174
          have h178 : IC O M := «proposition:III.02» M H P Q D W O h2 h7 (by bk) (by bk)
          have h179 : BE E O F := «lemma:III.02converse» M H P Q E F O h2 h29 h8 h9 (by bk) (by bk) h178
          have h180 : CR E F D W := ⟨O, h179, (show BE D O W by bk)⟩
          have h181 : RT E D F E W F := «proposition:III.22» M H P Q E D F W h2 h8 h7 h9 (by bk) h180 (by bk) (by bk)
          have h183 : EA E W F E L F := («lemma:supplements2» E D F E W F E D F E L F h181 (by bk) h61).1
          have h184 : AS E W F E W F E H F := «lemma:doublesum2» E H F E W F h171
          have h185 : AS E L F E L F E H F := «lemma:anglesumrespectscongruence» E W F E W F E H F E L F E L F h184 h183 h183
          have h186 : DA E H F E L F := «lemma:doublesum» E L F E H F h185
          exact (show (DA E H F E D F) ∨ (DA E H F E L F) ∨ (BE E H F) by bk)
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
              have h205 : AC B A C := «lemma:halfangleisacute» B A C B A C B G C h203 (by bk)
              obtain ⟨s, t, u, h206⟩ := id h205
              have h209 : AO E D F s t u := «lemma:angleorderrespectscongruence2» B A C s t u E D F (by bk) (by bk)
              have h210 : AC E D F := ⟨s, t, u, (show RR s t u by bk), h209⟩
              have h211 : AS E L F E L F E H F := «lemma:doublesum2» E H F E L F h201
              have h213 : AC E L F := «lemma:halfangleisacute» E L F E L F E H F h211 (by bk)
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
              have h223 : AC B A C := «lemma:halfangleisacute» B A C B A C B G C h221 (by bk)
              obtain ⟨s, t, u, h224⟩ := id h223
              have h227 : AO E D F s t u := «lemma:angleorderrespectscongruence2» B A C s t u E D F (by bk) (by bk)
              have h228 : AC E D F := ⟨s, t, u, (show RR s t u by bk), h227⟩
              have h229 : RR E D F := «lemma:III.31A» M H P Q D E F h2 h7 h8 h9 h219 (by bk) (by bk)
              obtain ⟨g, h, i, h230⟩ := id h228
              have h233 : EA E D F g h i := «lemma:Euclid4» E D F g h i h229 (by bk)
              have h234 : AO E D F E D F := «lemma:angleorderrespectscongruence» E D F g h i E D F (by bk) h233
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
              have h246 : AC B K C := «lemma:halfangleisacute» B K C B K C B G C h244 (by bk)
              obtain ⟨s, t, u, h248⟩ := id h246
              have h251 : AO E L F s t u := «lemma:angleorderrespectscongruence2» B K C s t u E L F (by bk) (by bk)
              have h252 : AC E L F := ⟨s, t, u, (show RR s t u by bk), h251⟩
              have h253 : AS E D F E D F E H F := «lemma:doublesum2» E H F E D F h242
              have h255 : AC E D F := «lemma:halfangleisacute» E D F E D F E H F h253 (by bk)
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
              have h271 : AC B K C := «lemma:halfangleisacute» B K C B K C B G C h269 (by bk)
              obtain ⟨s, t, u, h273⟩ := id h271
              have h276 : AO E L F s t u := «lemma:angleorderrespectscongruence2» B K C s t u E L F (by bk) (by bk)
              have h277 : AC E L F := ⟨s, t, u, (show RR s t u by bk), h276⟩
              have h278 : RR E L F := «lemma:III.31A» M H P Q L E F h2 h10 h8 h9 h267 (by bk) (by bk)
              obtain ⟨g, h, i, h279⟩ := id h277
              have h282 : EA E L F g h i := «lemma:Euclid4» E L F g h i h278 (by bk)
              have h283 : AO E L F E L F := «lemma:angleorderrespectscongruence» E L F g h i E L F (by bk) h282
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
              have h295 : AC E D F := «lemma:halfangleisacute» E D F E D F E H F h293 (by bk)
              obtain ⟨s, t, u, h296⟩ := id h295
              have h299 : AO B A C s t u := «lemma:angleorderrespectscongruence2» E D F s t u B A C (by bk) h13
              have h300 : AC B A C := ⟨s, t, u, (show RR s t u by bk), h299⟩
              have h301 : RR B A C := «lemma:III.31A» J G P Q A B C h1 h3 h4 h5 h289 (by bk) (by bk)
              obtain ⟨g, h, i, h302⟩ := id h300
              have h305 : EA B A C g h i := «lemma:Euclid4» B A C g h i h301 (by bk)
              have h306 : AO B A C B A C := «lemma:angleorderrespectscongruence» B A C g h i B A C (by bk) h305
              have h307 : ¬(AO B A C B A C) := «lemma:angletrichotomy» B A C B A C h306
              exact h307 h306
            exact Classical.byContradiction hf
          exact h308
        · have h327 : EE B C E F := by
            have hf : (¬(EE B C E F)) → False := by
              intro h311
              have h312 : AS E L F E L F E H F := «lemma:doublesum2» E H F E L F h310
              have h314 : AC E L F := «lemma:halfangleisacute» E L F E L F E H F h312 (by bk)
              obtain ⟨s, t, u, h315⟩ := id h314
              have h318 : AO B K C s t u := «lemma:angleorderrespectscongruence2» E L F s t u B K C (by bk) h62
              have h319 : AC B K C := ⟨s, t, u, (show RR s t u by bk), h318⟩
              have h320 : RR B K C := «lemma:III.31A» J G P Q K B C h1 h6 h4 h5 h289 (by bk) (by bk)
              obtain ⟨g, h, i, h321⟩ := id h319
              have h324 : EA B K C g h i := «lemma:Euclid4» B K C g h i h320 (by bk)
              have h325 : AO B K C B K C := «lemma:angleorderrespectscongruence» B K C g h i B K C (by bk) h324
              have h326 : ¬(AO B K C B K C) := «lemma:angletrichotomy» B K C B K C h325
              exact h326 h325
            exact Classical.byContradiction hf
          exact h327
        · have h331 : EE B C E F := «cn:sumofparts» B G E H C F (by bk) h33 h289 h329
          exact h331
      exact h333
  have h337 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h4, h6, h5, h2, h8, h10, h9, (show EE P Q P Q by bk), h335, h62⟩
  exact h337

end Euclid
