import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_02converse
import EuclidLean.L_III_18
import EuclidLean.L_III_31A
import EuclidLean.L_III_32A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_supplements2
import EuclidLean.L_twosides
import EuclidLean.Prop13
import EuclidLean.Prop32
import EuclidLean.PropIII_02
import EuclidLean.PropIII_21
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.32» (J G P Q E F B D A C : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : BE E B F) (h4 : ON D J) (h5 : NE D B) (h6 : ON A J) (h7 : OS A B D F) (h8 : ON C J) (h9 : OS C B D E) :
    (EA F B D B A D) ∧ (EA E B D B C D) := by
  obtain ⟨c, p, q, x, h10⟩ := id h2
  have h11 : ON B J := h10.2.1
  have h12 : CO E F x := h10.2.2.2.2.1
  have h13 : NE E F := h10.2.2.2.2.2
  have h14 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h11
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h11
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h14 h15
  have h17 : NE B D := «lemma:inequalitysymmetric» D B h5
  have h18 : E = E := «cn:equalityreflexive» E
  have h19 : F = F := «cn:equalityreflexive» F
  have h20 : CO E F E := Or.inr (Or.inl h18)
  have h21 : CO E F F := Or.inr (Or.inr (Or.inl h19))
  have h22 : CO E B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h23 : CO E F B := («lemma:collinearorder» E B F h22).2.2.2.1
  have h24 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
  obtain ⟨y, h25⟩ := id h24
  have h26 : CO E F y := h25.2.2.1
  have h27 : RR y B G := h25.2.2.2
  have h28 : NC y B G := «lemma:rightangleNC» y B G h27
  have h29 : CO y B E := «lemma:collinear5» E F y B E h13 h26 h23 h20
  have h30 : CO y B F := «lemma:collinear5» E F y B F h13 h26 h23 h21
  have h31 : NC E F G := «lemma:NChelper» y B G E F h28 h29 h30 h13
  have h32 : NE B F := («lemma:betweennotequal» E B F h3).1
  have h33 : NE F B := «lemma:inequalitysymmetric» B F h32
  have h34 : NE E B := («lemma:betweennotequal» E B F h3).2.1
  have h35 : NE B E := «lemma:inequalitysymmetric» E B h34
  have h36 : RR F B G := «lemma:collinearright» y B G F h27 h30 h33
  have h37 : RR E B G := «lemma:collinearright» y B G E h27 h29 h34
  have h38 : G = G := «cn:equalityreflexive» G
  have h39 : (G = G) ∨ (LT G G P Q) := Or.inl h38
  have h40 : IC G J := ⟨G, P, Q, h1, Or.inl h38⟩
  have h41 : NE B G := «lemma:inequalitysymmetric» G B h14
  obtain ⟨I, H, h42⟩ := «postulate:line-circle» J G P Q G B h1 h40 h41
  have h43 : BE B G H := h42.2.1
  have h44 : ON H J := h42.2.2.2.1
  have h45 : (BE B H G) ∨ (H = G) ∨ (BE B G H) := Or.inr (Or.inr (h43))
  have h46 : RA B G H := «lemma:ray4» B H G (Or.inr (Or.inr (h43))) h41
  have h47 : RR F B H := «lemma:8.3» F B G H h36 h46
  have h48 : RR E B H := «lemma:8.3» E B G H h37 h46
  have h49 : SS G G E F := «lemma:samesidereflexive» E F G h31
  have h50 : SS G H E F := «lemma:sameside2» G G E F B H h49 h22 h46
  have h51 : SS H G E F := («lemma:samesidesymmetric» G H E F h50).1
  have h52 : SS D G E F := «lemma:III.32A» J G P Q E F B D h1 h2 h4 h5
  have h53 : SS G D E F := («lemma:samesidesymmetric» D G E F h52).1
  have h54 : SS H D E F := «lemma:samesidetransitive» H G E F D h51 h53
  have h55 : SS D H E F := («lemma:samesidesymmetric» H D E F h54).1
  obtain ⟨t, r, s, h56⟩ := id h52
  have h57 : NC E F D := h56.2.2.2.2.1
  have h58 : NC E B D := «lemma:NChelper» E F D E B h57 h20 h23 h34
  have h59 : NC B D E := («lemma:NCorder» E B D h58).2.1
  have h60 : B = B := «cn:equalityreflexive» B
  have h61 : CO B D B := Or.inr (Or.inl h60)
  have h62 : OS E B D F := ⟨B, h3, h61, h59⟩
  have h63 : OS F B D E := «lemma:oppositesidesymmetric» E B D F h62
  obtain ⟨o, h64⟩ := id h63
  have h65 : NC B D F := h64.2.2
  obtain ⟨v, h66⟩ := id h7
  have h67 : BE A v F := h66.1
  have h68 : CO B D v := h66.2.1
  have h69 : NC B D A := h66.2.2
  have h70 : NE B A := («lemma:NCdistinct» B D A h69).2.2.1
  have h71 : NE A B := «lemma:inequalitysymmetric» B A h70
  have h72 : NE A D := («lemma:NCdistinct» B D A h69).2.2.2.2.1
  obtain ⟨u, h73⟩ := id h9
  have h74 : BE C u E := h73.1
  have h75 : CO B D u := h73.2.1
  have h76 : NC B D C := h73.2.2
  have h77 : NE B C := («lemma:NCdistinct» B D C h76).2.2.1
  have h78 : NE C B := «lemma:inequalitysymmetric» B C h77
  have h79 : NE C D := («lemma:NCdistinct» B D C h76).2.2.2.2.1
  have h80 : NC F B D := («lemma:NCorder» B D F h65).2.2.1
  have h81 : NC E B D := («lemma:NCorder» B D E h59).2.2.1
  have h331 : (EA F B D B A D) ∧ (EA E B D B C D) := by
    have hor : (D = H) ∨ (NE D H) := Classical.byCases (fun h : D = H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h83 | h94
    · have h84 : H = D := «lemma:equalitysymmetric» D H h83
      have h85 : BE B G D := by subst h83; exact h43
      have h86 : RR F B D := by subst h83; exact h47
      have h87 : RR E B D := by subst h83; exact h48
      have h88 : RR B A D := «lemma:III.31A» J G P Q A B D h1 h6 h11 h4 h85 h71 h72
      have h89 : RR B C D := «lemma:III.31A» J G P Q C B D h1 h8 h11 h4 h85 h78 h79
      have h90 : EA F B D B A D := «lemma:Euclid4» F B D B A D h86 h88
      have h91 : EA E B D B C D := «lemma:Euclid4» E B D B C D h87 h89
      have h92 : (EA F B D B A D) ∧ (EA E B D B C D) := ⟨h90, h91⟩
      exact h92
    · have h95 : EE G B G D := «lemma:radiiequal» J G P Q B D h1 h11 h4
      have h96 : EE G B G H := «lemma:radiiequal» J G P Q B H h1 h11 h44
      have h97 : NE B H := («lemma:betweennotequal» B G H h43).2.2
      have h98 : NC B D H := «lemma:circleNC» G B D H h95 h96 h41 h17 h97 h94
      obtain ⟨d, a, b, h99⟩ := id h51
      have h100 : NC E F H := h99.2.2.2.2.1
      have h101 : NE H F := («lemma:NCdistinct» E F H h100).2.2.2.2.1
      have h102 : NE F H := «lemma:inequalitysymmetric» H F h101
      have h103 : NC F E H := («lemma:NCorder» E F H h100).1
      have h104 : NE E H := («lemma:NCdistinct» F E H h103).2.1
      have h105 : CO F E B := («lemma:collinearorder» E F B h23).1
      have h106 : CO F E E := («lemma:collinearorder» E F E h20).1
      have h107 : CO F E F := («lemma:collinearorder» E F F h21).1
      have h108 : NC F E D := («lemma:NCorder» E F D h57).1
      have h109 : SS D H F E := «lemma:samesideflip» D H E F h55
      have h110 : BE F B E := «axiom:betweennesssymmetry» E B F h3
      have h111 : (SS H F B D) ∨ (OS H B D F) := «lemma:twosides» B D H F h17 h101 h98 h65
      have h329 : (EA F B D B A D) ∧ (EA E B D B C D) := by
        rcases h111 with h220 | h113
        · have h221 : OS H B D E := «lemma:planeseparation» H F B D E h220 h63
          obtain ⟨m, h222⟩ := id h221
          have h223 : BE H m E := h222.1
          have h224 : CO B D m := h222.2.1
          have h225 : NC B D H := h98
          have h226 : SS H C B D := ⟨E, m, u, h224, h75, h223, h74, h225, h76⟩
          have h227 : RR B D H := «lemma:III.31A» J G P Q D B H h1 h4 h11 h44 h43 h5 h94
          have h228 : NE D H := («lemma:NCdistinct» B D H h225).2.1
          have h229 : NE H D := «lemma:inequalitysymmetric» D H h228
          obtain ⟨w, h230⟩ := «lemma:extension» H D H D h229 h229
          have h231 : BE H D w := h230.1
          have h232 : NC B H D := («lemma:NCorder» B D H h225).2.2.2.1
          have h233 : TR B H D := h232
          have h234 : AS D B H B H D B D w := «proposition:32» B H D w h233 h231
          have h235 : RR H D B := «lemma:8.2» B D H h227
          have h236 : CO H D w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h231))))
          have h237 : NE D w := («lemma:betweennotequal» H D w h231).1
          have h238 : NE w D := «lemma:inequalitysymmetric» D w h237
          have h239 : RR w D B := «lemma:collinearright» H D B w h235 h236 h238
          have h240 : RR B D w := «lemma:8.2» w D B h239
          have h241 : BE E m H := «axiom:betweennesssymmetry» H m E h223
          have h242 : (BE E m H) ∨ (m = H) ∨ (BE E H m) := Or.inl h241
          have h243 : RA E H m := «lemma:ray4» E m H (Or.inl h241) h104
          have h244 : SS D m F E := «lemma:sameside2» D H F E E m h109 h106 h243
          have h245 : SS m D F E := («lemma:samesidesymmetric» D m F E h244).1
          obtain ⟨j, h, i, h246⟩ := id h245
          have h247 : NC F E m := h246.2.2.2.2.1
          have h248 : (B = D) ∨ (B = m) ∨ (D = m) ∨ (BE D B m) ∨ (BE B D m) ∨ (BE B m D) := h224
          have h284 : RA B D m := by
            rcases h248 with h250 | h255 | h261 | h266 | h276 | h280
            · have h253 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h251
                  have h252 : NE B D := h17
                  exact h252 h250
                exact Classical.byContradiction hf
              exact h253
            · have h259 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h256
                  have h257 : CO F E m := by subst h255; exact h105
                  have h258 : NC F E m := h246.2.2.2.2.1
                  exact nc_co_false h258 h257
                exact Classical.byContradiction hf
              exact h259
            · have h262 : m = D := «lemma:equalitysymmetric» D m h261
              have h263 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inr (Or.inl h262)
              have h264 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inl h262)) h17
              exact h264
            · have h274 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h267
                  have h268 : OS D F E m := ⟨B, h266, h105, h108⟩
                  have h269 : OS m F E m := «lemma:planeseparation» m D F E m h245 h268
                  obtain ⟨k, h270⟩ := id h269
                  have h271 : BE m k m := h270.1
                  have h272 : NE m m := («lemma:betweennotequal» m k m h271).2.2
                  have h273 : m = m := «cn:equalityreflexive» m
                  exact h272 h273
                exact Classical.byContradiction hf
              exact h274
            · have h277 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inr (Or.inr (h276))
              have h278 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inr (h276))) h17
              exact h278
            · have h281 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inl h280
              have h282 : RA B D m := «lemma:ray4» B m D (Or.inl h280) h17
              exact h282
          have h285 : NC H B D := («lemma:NCorder» B H D h232).1
          have h286 : EA H B D H B D := «lemma:equalanglesreflexive» H B D h285
          have h287 : H = H := «cn:equalityreflexive» H
          have h288 : NE B H := («lemma:NCdistinct» B H D h232).1
          have h289 : (BE B H H) ∨ (H = H) ∨ (BE B H H) := Or.inr (Or.inl h287)
          have h290 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl h287)) h288
          have h291 : EA H B D H B m := «lemma:equalangleshelper» H B D H B D H m h286 h290 h284
          have h292 : NC D B E := («lemma:NCorder» B D E h59).1
          have h293 : EA D B E D B E := «lemma:equalanglesreflexive» D B E h292
          have h294 : E = E := «cn:equalityreflexive» E
          have h295 : (BE B E E) ∨ (E = E) ∨ (BE B E E) := Or.inr (Or.inl h18)
          have h296 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl h294)) h35
          have h297 : EA D B E m B E := «lemma:equalangleshelper» D B E D B E m E h293 h284 h296
          have h298 : AS H B D D B E H B E := ⟨m, h291, h297, h223⟩
          have h299 : NC D B H := («lemma:NCorder» B D H h225).1
          have h300 : EA D B H H B D := «lemma:ABCequalsCBA» D B H h299
          have h301 : NC B H D := («lemma:NCorder» H B D h285).1
          have h302 : EA B H D B H D := «lemma:equalanglesreflexive» B H D h301
          have h303 : AS H B D B H D B D w := «lemma:anglesumrespectscongruence» D B H B H D B D w H B D B H D h234 h300 h302
          have h304 : RR H B E := «lemma:8.2» E B H h48
          have h305 : EA B D w H B E := «lemma:Euclid4» B D w H B E h240 h304
          have h306 : AS H B D B H D H B E := «lemma:anglesumcongruence» H B D B H D B D w H B E h303 h305
          have h307 : EA D B E B H D := «lemma:anglesubtraction» H B D D B E H B E B H D h298 h306
          have h308 : EA B H D B C D := «proposition:III.21» J G P Q H B D C h1 h44 h11 h4 h8 h226
          have h309 : EA D B E B C D := «lemma:equalanglestransitive» D B E B H D B C D h307 h308
          have h310 : EA E B D D B E := «lemma:ABCequalsCBA» E B D h81
          have h311 : EA E B D B C D := «lemma:equalanglestransitive» E B D D B E B C D h310 h309
          have h312 : SS C F B D := ⟨E, u, B, h75, h61, h74, h110, h76, h65⟩
          have h313 : OS F B D A := «lemma:oppositesidesymmetric» A B D F h7
          have h314 : OS C B D A := «lemma:planeseparation» C F B D A h312 h313
          obtain ⟨n, h315⟩ := id h314
          have h316 : BE C n A := h315.1
          have h317 : CO B D n := h315.2.1
          have h318 : IC n J := «proposition:III.02» J G P Q C A n h1 h8 h6 h316
          have h319 : BE B n D := «lemma:III.02converse» J G P Q B D n h1 h16 h11 h4 h17 h317 h318
          have h320 : CR B D C A := ⟨n, h319, h316⟩
          have h321 : RT B C D B A D := «proposition:III.22» J G P Q B C D A h1 h11 h8 h4 h6 h320 h77 h79
          have h322 : RT E B D D B F := «proposition:13» F B E D h110 h292
          have h323 : EA D B F B A D := («lemma:supplements2» E B D D B F B C D B A D h322 h311 h321).1
          have h324 : EA F B D D B F := «lemma:ABCequalsCBA» F B D h80
          have h325 : EA F B D B A D := «lemma:equalanglestransitive» F B D D B F B A D h324 h323
          have h326 : (EA E B D B C D) ∧ (EA F B D B A D) := ⟨h311, h325⟩
          have h327 : (EA F B D B A D) ∧ (EA E B D B C D) := ⟨h325, h311⟩
          exact h327
        · obtain ⟨m, h114⟩ := id h113
          have h115 : BE H m F := h114.1
          have h116 : CO B D m := h114.2.1
          have h117 : NC B D H := h98
          have h118 : SS H A B D := ⟨F, m, v, h116, h68, h115, h67, h117, h69⟩
          have h119 : RR B D H := «lemma:III.31A» J G P Q D B H h1 h4 h11 h44 h43 h5 h94
          have h120 : NE D H := («lemma:NCdistinct» B D H h117).2.1
          have h121 : NE H D := «lemma:inequalitysymmetric» D H h120
          obtain ⟨w, h122⟩ := «lemma:extension» H D H D h121 h121
          have h123 : BE H D w := h122.1
          have h124 : NC B H D := («lemma:NCorder» B D H h117).2.2.2.1
          have h125 : TR B H D := h124
          have h126 : AS D B H B H D B D w := «proposition:32» B H D w h125 h123
          have h127 : RR H D B := «lemma:8.2» B D H h119
          have h128 : CO H D w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h123))))
          have h129 : NE D w := («lemma:betweennotequal» H D w h123).1
          have h130 : NE w D := «lemma:inequalitysymmetric» D w h129
          have h131 : RR w D B := «lemma:collinearright» H D B w h127 h128 h130
          have h132 : RR B D w := «lemma:8.2» w D B h131
          have h133 : BE F m H := «axiom:betweennesssymmetry» H m F h115
          have h134 : (BE F m H) ∨ (m = H) ∨ (BE F H m) := Or.inl h133
          have h135 : RA F H m := «lemma:ray4» F m H (Or.inl h133) h102
          have h136 : SS D m E F := «lemma:sameside2» D H E F F m h55 h21 h135
          have h137 : SS m D E F := («lemma:samesidesymmetric» D m E F h136).1
          obtain ⟨j, h, i, h138⟩ := id h137
          have h139 : NC E F m := h138.2.2.2.2.1
          have h140 : (B = D) ∨ (B = m) ∨ (D = m) ∨ (BE D B m) ∨ (BE B D m) ∨ (BE B m D) := h116
          have h176 : RA B D m := by
            rcases h140 with h142 | h147 | h153 | h158 | h168 | h172
            · have h145 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h143
                  have h144 : NE B D := h17
                  exact h144 h142
                exact Classical.byContradiction hf
              exact h145
            · have h151 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h148
                  have h149 : CO E F m := by subst h147; exact h23
                  have h150 : NC E F m := h138.2.2.2.2.1
                  exact nc_co_false h150 h149
                exact Classical.byContradiction hf
              exact h151
            · have h154 : m = D := «lemma:equalitysymmetric» D m h153
              have h155 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inr (Or.inl h154)
              have h156 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inl h154)) h17
              exact h156
            · have h166 : RA B D m := by
                have hf : (¬(RA B D m)) → False := by
                  intro h159
                  have h160 : OS D E F m := ⟨B, h158, h23, h57⟩
                  have h161 : OS m E F m := «lemma:planeseparation» m D E F m h137 h160
                  obtain ⟨k, h162⟩ := id h161
                  have h163 : BE m k m := h162.1
                  have h164 : NE m m := («lemma:betweennotequal» m k m h163).2.2
                  have h165 : m = m := «cn:equalityreflexive» m
                  exact h164 h165
                exact Classical.byContradiction hf
              exact h166
            · have h169 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inr (Or.inr (h168))
              have h170 : RA B D m := «lemma:ray4» B m D (Or.inr (Or.inr (h168))) h17
              exact h170
            · have h173 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inl h172
              have h174 : RA B D m := «lemma:ray4» B m D (Or.inl h172) h17
              exact h174
          have h177 : NC H B D := («lemma:NCorder» B H D h124).1
          have h178 : EA H B D H B D := «lemma:equalanglesreflexive» H B D h177
          have h179 : H = H := «cn:equalityreflexive» H
          have h180 : NE B H := («lemma:NCdistinct» B H D h124).1
          have h181 : (BE B H H) ∨ (H = H) ∨ (BE B H H) := Or.inr (Or.inl h179)
          have h182 : RA B H H := «lemma:ray4» B H H (Or.inr (Or.inl h179)) h180
          have h183 : EA H B D H B m := «lemma:equalangleshelper» H B D H B D H m h178 h182 h176
          have h184 : NC D B F := («lemma:NCorder» B D F h65).1
          have h185 : EA D B F D B F := «lemma:equalanglesreflexive» D B F h184
          have h186 : F = F := «cn:equalityreflexive» F
          have h187 : (BE B F F) ∨ (F = F) ∨ (BE B F F) := Or.inr (Or.inl h19)
          have h188 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl h186)) h32
          have h189 : EA D B F m B F := «lemma:equalangleshelper» D B F D B F m F h185 h176 h188
          have h190 : AS H B D D B F H B F := ⟨m, h183, h189, h115⟩
          have h191 : NC D B H := («lemma:NCorder» B D H h117).1
          have h192 : EA D B H H B D := «lemma:ABCequalsCBA» D B H h191
          have h193 : NC B H D := («lemma:NCorder» H B D h177).1
          have h194 : EA B H D B H D := «lemma:equalanglesreflexive» B H D h193
          have h195 : AS H B D B H D B D w := «lemma:anglesumrespectscongruence» D B H B H D B D w H B D B H D h126 h192 h194
          have h196 : RR H B F := «lemma:8.2» F B H h47
          have h197 : EA B D w H B F := «lemma:Euclid4» B D w H B F h132 h196
          have h198 : AS H B D B H D H B F := «lemma:anglesumcongruence» H B D B H D B D w H B F h195 h197
          have h199 : EA D B F B H D := «lemma:anglesubtraction» H B D D B F H B F B H D h190 h198
          have h200 : EA B H D B A D := «proposition:III.21» J G P Q H B D A h1 h44 h11 h4 h6 h118
          have h201 : EA D B F B A D := «lemma:equalanglestransitive» D B F B H D B A D h199 h200
          have h202 : EA F B D D B F := «lemma:ABCequalsCBA» F B D h80
          have h203 : EA F B D B A D := «lemma:equalanglestransitive» F B D D B F B A D h202 h201
          have h204 : SS A E B D := ⟨F, v, B, h68, h61, h67, h3, h69, h59⟩
          have h205 : OS E B D C := «lemma:oppositesidesymmetric» C B D E h9
          have h206 : OS A B D C := «lemma:planeseparation» A E B D C h204 h205
          obtain ⟨n, h207⟩ := id h206
          have h208 : BE A n C := h207.1
          have h209 : CO B D n := h207.2.1
          have h210 : IC n J := «proposition:III.02» J G P Q A C n h1 h6 h8 h208
          have h211 : BE B n D := «lemma:III.02converse» J G P Q B D n h1 h16 h11 h4 h17 h209 h210
          have h212 : CR B D A C := ⟨n, h211, h208⟩
          have h213 : RT B A D B C D := «proposition:III.22» J G P Q B A D C h1 h11 h6 h4 h8 h212 h70 h72
          have h214 : RT F B D D B E := «proposition:13» E B F D h3 h184
          have h215 : EA D B E B C D := («lemma:supplements2» F B D D B E B A D B C D h214 h203 h213).1
          have h216 : EA E B D D B E := «lemma:ABCequalsCBA» E B D h81
          have h217 : EA E B D B C D := «lemma:equalanglestransitive» E B D D B E B C D h216 h215
          have h218 : (EA F B D B A D) ∧ (EA E B D B C D) := ⟨h203, h217⟩
          exact h218
      exact h329
  exact h331

end Euclid
