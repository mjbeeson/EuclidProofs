import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_02converse
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_midpointunique
import EuclidLean.L_partnotequalwhole
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_twosides

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.04» (J F A B C D E : 𝕄) (h1 : CI J F F A) (h2 : EE F A F B) (h3 : EE F A F C) (h4 : EE F A F D) (h5 : CU A C B D E) (h6 : MI A E C) (h7 : MI B E D) :
    E = F := by
  have h8 : BE A E C := h5.1
  have h9 : BE B E D := h5.2.1
  have h10 : NC A C B := h5.2.2.1
  have h11 : NC A C D := h5.2.2.2
  have h12 : NC A B C := («lemma:NCorder» A C B h10).2.2.2.1
  have h13 : NC A D C := («lemma:NCorder» A C D h11).2.2.2.1
  have h14 : EE A E E C := h6.2
  have h15 : EE B E E D := h7.2
  have h16 : EE E D D E := «cn:equalityreverse» E D
  have h17 : EE B E D E := «lemma:congruencetransitive» B E E D D E h15 h16
  have h18 : EE E C C E := «cn:equalityreverse» E C
  have h19 : EE A E C E := «lemma:congruencetransitive» A E E C C E h14 h18
  have h366 : E = F := by
    have hf : (NE E F) → False := by
      intro h20
      have h65 : NC A C F := by
        have hf : (CO A C F) → False := by
          intro h21
          have h22 : (A = C) ∨ (A = F) ∨ (C = F) ∨ (BE C A F) ∨ (BE A C F) ∨ (BE A F C) := h21
          have h64 : E = F := by
            rcases h22 with h24 | h29 | h38 | h46 | h52 | h59
            · have h27 : E = F := by
                have hf : (NE E F) → False := by
                  intro h25
                  have h26 : NE A C := («lemma:NCdistinct» A C D h11).1
                  exact h26 h24
                exact Classical.byContradiction hf
              exact h27
            · have h36 : E = F := by
                have hf : (NE E F) → False := by
                  intro h30
                  have h31 : EE A A A C := by subst h29; exact h3
                  have h32 : EE A C A A := «lemma:congruencesymmetric» A A A C h31
                  have h33 : NE A C := («lemma:NCdistinct» A C D h11).1
                  have h34 : NE A A := «axiom:nocollapse» A C A A h33 h32
                  have h35 : A = A := «cn:equalityreflexive» A
                  exact h34 h35
                exact Classical.byContradiction hf
              exact h36
            · have h44 : E = F := by
                have hf : (NE E F) → False := by
                  intro h39
                  have h40 : EE C A C C := by subst h38; exact h3
                  have h41 : NE C A := («lemma:NCdistinct» A C D h11).2.2.2.1
                  have h42 : NE C C := «axiom:nocollapse» C A C C h41 h40
                  have h43 : C = C := «cn:equalityreflexive» C
                  exact h42 h43
                exact Classical.byContradiction hf
              exact h44
            · have h50 : E = F := by
                have hf : (NE E F) → False := by
                  intro h47
                  have h48 : BE F A C := «axiom:betweennesssymmetry» C A F h46
                  have h49 : ¬(EE F A F C) := «lemma:partnotequalwhole» F A C h48
                  exact h49 h3
                exact Classical.byContradiction hf
              exact h50
            · have h57 : E = F := by
                have hf : (NE E F) → False := by
                  intro h53
                  have h54 : BE F C A := «axiom:betweennesssymmetry» A C F h52
                  have h55 : EE F C F A := «lemma:congruencesymmetric» F A F C h3
                  have h56 : ¬(EE F C F A) := «lemma:partnotequalwhole» F C A h54
                  exact h56 h55
                exact Classical.byContradiction hf
              exact h57
            · have h60 : EE A F F C := («lemma:congruenceflip» F A F C h3).2.1
              have h61 : MI A F C := ⟨h59, h60⟩
              have h62 : E = F := «lemma:midpointunique» A E C F h6 h61
              exact h62
          exact h20 h64
        exact nc_of_not_co hf
      have h66 : EE F B F A := «lemma:congruencesymmetric» F A F B h2
      have h67 : EE F B F D := «lemma:congruencetransitive» F B F A F D h66 h4
      have h68 : EE F D F A := «lemma:congruencesymmetric» F A F D h4
      have h69 : EE F D F B := «lemma:congruencetransitive» F D F A F B h68 h2
      have h70 : NE B D := («lemma:betweennotequal» B E D h9).2.2
      have h71 : NE B A := («lemma:NCdistinct» A B C h12).2.2.2.1
      have h72 : NE D A := («lemma:NCdistinct» A D C h13).2.2.2.1
      have h113 : NC B D F := by
        have hf : (CO B D F) → False := by
          intro h73
          have h74 : (B = D) ∨ (B = F) ∨ (D = F) ∨ (BE D B F) ∨ (BE B D F) ∨ (BE B F D) := h73
          have h112 : E = F := by
            rcases h74 with h76 | h81 | h88 | h95 | h101 | h107
            · have h79 : E = F := by
                have hf : (NE E F) → False := by
                  intro h77
                  have h78 : NE B D := h70
                  exact h78 h76
                exact Classical.byContradiction hf
              exact h79
            · have h86 : E = F := by
                have hf : (NE E F) → False := by
                  intro h82
                  have h83 : EE B A B B := by subst h81; exact h2
                  have h84 : NE B B := «axiom:nocollapse» B A B B h71 h83
                  have h85 : B = B := «cn:equalityreflexive» B
                  exact h84 h85
                exact Classical.byContradiction hf
              exact h86
            · have h93 : E = F := by
                have hf : (NE E F) → False := by
                  intro h89
                  have h90 : EE D A D D := by subst h88; exact h4
                  have h91 : NE D D := «axiom:nocollapse» D A D D h72 h90
                  have h92 : D = D := «cn:equalityreflexive» D
                  exact h91 h92
                exact Classical.byContradiction hf
              exact h93
            · have h99 : E = F := by
                have hf : (NE E F) → False := by
                  intro h96
                  have h97 : BE F B D := «axiom:betweennesssymmetry» D B F h95
                  have h98 : ¬(EE F B F D) := «lemma:partnotequalwhole» F B D h97
                  exact h98 h67
                exact Classical.byContradiction hf
              exact h99
            · have h105 : E = F := by
                have hf : (NE E F) → False := by
                  intro h102
                  have h103 : BE F D B := «axiom:betweennesssymmetry» B D F h101
                  have h104 : ¬(EE F D F B) := «lemma:partnotequalwhole» F D B h103
                  exact h104 h69
                exact Classical.byContradiction hf
              exact h105
            · have h108 : EE B F F D := («lemma:congruenceflip» F B F D h67).2.1
              have h109 : MI B F D := ⟨h107, h108⟩
              have h110 : E = F := «lemma:midpointunique» B E D F h7 h109
              exact h110
          exact h20 h112
        exact nc_of_not_co hf
      have h114 : NE F E := «lemma:inequalitysymmetric» E F h20
      have h115 : EE F B F D := «cn:congruencetransitive» F A F B F D h2 h4
      have h116 : EE B F D F := («lemma:congruenceflip» F B F D h115).1
      have h117 : EE A F C F := («lemma:congruenceflip» F A F C h3).1
      have h118 : RR B E F := ⟨D, h9, h17, h116, h20⟩
      have h119 : RR A E F := ⟨C, h8, h19, h117, h20⟩
      have h120 : EE D F B F := «lemma:congruencesymmetric» B F D F h116
      have h121 : EE D E B E := «lemma:congruencesymmetric» B E D E h17
      have h122 : BE D E B := «axiom:betweennesssymmetry» B E D h9
      have h123 : RR D E F := ⟨B, h122, h121, h120, h20⟩
      have h124 : EE B E D E := («lemma:congruenceflip» B E E D h15).2.2
      have h125 : EE D E B E := «lemma:congruencesymmetric» B E D E h124
      have h126 : EE D F B F := «lemma:congruencesymmetric» B F D F h116
      have h127 : RR D E F := ⟨B, h122, h125, h126, h20⟩
      have h128 : EE C F A F := «lemma:congruencesymmetric» A F C F h117
      have h129 : BE C E A := «axiom:betweennesssymmetry» A E C h8
      have h130 : EE C E A E := «lemma:congruencesymmetric» A E C E h19
      have h131 : EE C F A F := «lemma:congruencesymmetric» A F C F h117
      have h132 : RR C E F := ⟨A, h129, h130, h131, h20⟩
      have h133 : EA B E F A E F := «lemma:Euclid4» B E F A E F h118 h119
      have h134 : EA B E F C E F := «lemma:Euclid4» B E F C E F h118 h132
      have h135 : NE A E := («lemma:betweennotequal» A E C h8).2.1
      have h136 : NE F A := («lemma:NCdistinct» A C F h65).2.2.2.2.2
      have h137 : NE A C := («lemma:NCdistinct» A C F h65).1
      have h138 : EE F A F A := «cn:congruencereflexive» F A
      have h139 : ON A J := ⟨F, A, F, h1, h138, h136⟩
      have h140 : EE F C F A := «lemma:congruencesymmetric» F A F C h3
      have h141 : ON C J := ⟨F, A, F, h1, h140, h136⟩
      have h142 : NE F B := («lemma:NCdistinct» B D F h113).2.2.2.2.2
      have h143 : (SS F B A C) ∨ (OS F A C B) := «lemma:twosides» A C F B h137 h142 h65 h10
      have h365 : E = F := by
        rcases h143 with h249 | h145
        · have h250 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h251 : CO A C E := («lemma:collinearorder» A E C h250).2.2.2.1
          have h252 : OS B A C D := ⟨E, h9, h251, h10⟩
          have h253 : OS F A C D := «lemma:planeseparation» F B A C D h249 h252
          obtain ⟨M, h254⟩ := id h253
          have h255 : BE F M D := h254.1
          have h256 : CO A C M := h254.2.1
          have h257 : EE F M F M := «cn:congruencereflexive» F M
          have h258 : LT F M F D := ⟨M, h255, h257⟩
          have h259 : LT F M F A := «lemma:lessthancongruence» F M F D F A h258 h68
          have h260 : (M = F) ∨ (LT F M F A) := Or.inr (h259)
          have h261 : IC M J := ⟨F, F, A, h1, Or.inr (h259)⟩
          have h262 : BE A M C := «lemma:III.02converse» J F F A A C M h1 h136 h139 h141 h137 h256 h261
          have h263 : BE D M F := «axiom:betweennesssymmetry» F M D h255
          have h264 : D = D := «cn:equalityreflexive» D
          have h265 : NE E D := («lemma:betweennotequal» B E D h9).1
          have h266 : NE D E := «lemma:inequalitysymmetric» E D h265
          have h267 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h264)) h265
          have h268 : F = F := «cn:equalityreflexive» F
          have h269 : M = M := «cn:equalityreflexive» M
          have h270 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h268)) h20
          have h271 : NE A D := («lemma:NCdistinct» A D C h13).1
          have h272 : NE A E := («lemma:betweennotequal» A E C h8).2.1
          have h273 : NE E A := «lemma:inequalitysymmetric» A E h272
          have h274 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h275 : CO E A C := («lemma:collinearorder» A E C h274).1
          have h279 : NC D E A := by
            have hf : (CO D E A) → False := by
              intro h276
              have h277 : CO E A D := («lemma:collinearorder» D E A h276).2.1
              have h278 : CO A D C := «lemma:collinear4» E A D C h277 h275 h273
              exact nc_co_false h13 h278
            exact nc_of_not_co hf
          have h280 : EE E F E F := «cn:congruencereflexive» E F
          have h281 : EE E M E M := «cn:congruencereflexive» E M
          have h282 : EE F M F M := «cn:congruencereflexive» F M
          have h283 : NC A F C := («lemma:NCorder» A C F h65).2.2.2.1
          have h284 : CO A C E := («lemma:collinearorder» E A C h275).2.1
          have h285 : A = A := «cn:equalityreflexive» A
          have h286 : CO A C A := Or.inr (Or.inl h285)
          have h287 : NE A E := («lemma:betweennotequal» A E C h8).2.1
          have h288 : NC A E F := «lemma:NChelper» A C F A E h65 h286 h284 h287
          have h289 : NC F E A := («lemma:NCorder» A E F h288).2.2.2.2
          have h290 : BE F M D := «axiom:betweennesssymmetry» D M F h263
          have h313 : ¬(BE E M A) := by
            intro h292
            have h293 : NE E A := («lemma:betweennotequal» C E A h129).1
            have h294 : NE E M := («lemma:betweennotequal» E M A h292).2.1
            have h295 : RA E A M := «lemma:ray4» E M A (Or.inl h292) h293
            have h296 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl h269)) h294
            have h297 : EA F E A F E M := ⟨F, M, F, M, h270, h295, h270, h296, h280, h281, h282, h289⟩
            have h298 : F = F := «cn:equalityreflexive» F
            have h299 : NE A E := («lemma:betweennotequal» A E C h8).2.1
            have h300 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h298)) h20
            have h301 : AO F E A F E D := ⟨F, M, D, h290, h300, h267, h297⟩
            have h302 : EA F E A A E F := «lemma:ABCequalsCBA» F E A h289
            have h303 : NC D E F := «lemma:rightangleNC» D E F h127
            have h304 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h303
            have h305 : EA A E F F E A := «lemma:ABCequalsCBA» A E F h288
            have h306 : AO F E A D E F := «lemma:angleorderrespectscongruence» F E A F E D D E F h301 h304
            have h307 : AO A E F D E F := «lemma:angleorderrespectscongruence2» F E A D E F A E F h306 h305
            have h308 : RR A E F := h119
            have h309 : RR D E F := h123
            have h310 : EA A E F D E F := «lemma:Euclid4» A E F D E F h308 h309
            have h311 : AO A E F A E F := «lemma:angleorderrespectscongruence» A E F D E F A E F h307 h310
            have h312 : ¬(AO A E F A E F) := «lemma:angletrichotomy» A E F A E F h311
            exact h312 h311
          have h314 : NC C A F := («lemma:NCorder» A C F h65).1
          have h315 : CO C A E := («lemma:collinearorder» A C E h284).1
          have h316 : C = C := «cn:equalityreflexive» C
          have h317 : CO C A C := Or.inr (Or.inl h316)
          have h318 : NE E C := («lemma:betweennotequal» A E C h8).1
          have h319 : NE C E := «lemma:inequalitysymmetric» E C h318
          have h320 : NC C E F := «lemma:NChelper» C A F C E h314 h317 h315 h319
          have h321 : NC F E C := («lemma:NCorder» C E F h320).2.2.2.2
          have h343 : ¬(BE E M C) := by
            intro h322
            have h323 : NE E C := («lemma:betweennotequal» A E C h8).1
            have h324 : NE E M := («lemma:betweennotequal» E M C h322).2.1
            have h325 : RA E C M := «lemma:ray4» E M C (Or.inl h322) h323
            have h326 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl h269)) h324
            have h327 : EA F E C F E M := ⟨F, M, F, M, h270, h325, h270, h326, h280, h281, h282, h321⟩
            have h328 : F = F := «cn:equalityreflexive» F
            have h329 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h328)) h20
            have h330 : AO F E C F E D := ⟨F, M, D, h290, h329, h267, h327⟩
            have h331 : EA F E C C E F := «lemma:ABCequalsCBA» F E C h321
            have h332 : NC B E F := «lemma:rightangleNC» B E F h118
            have h333 : RR D E F := h123
            have h334 : NC D E F := «lemma:rightangleNC» D E F h333
            have h335 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h334
            have h336 : EA C E F F E C := «lemma:ABCequalsCBA» C E F h320
            have h337 : AO F E C D E F := «lemma:angleorderrespectscongruence» F E C F E D D E F h330 h335
            have h338 : AO C E F D E F := «lemma:angleorderrespectscongruence2» F E C D E F C E F h337 h336
            have h339 : RR C E F := h132
            have h340 : EA C E F D E F := «lemma:Euclid4» C E F D E F h339 h333
            have h341 : AO C E F C E F := «lemma:angleorderrespectscongruence» C E F D E F C E F h338 h340
            have h342 : ¬(AO C E F C E F) := «lemma:angletrichotomy» C E F C E F h341
            exact h342 h341
          have h346 : ¬(BE A M E) := by
            intro h344
            have h345 : BE E M A := «axiom:betweennesssymmetry» A M E h344
            exact h313 h345
          have h347 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h263))))
          have h351 : NE M E := by
            intro h348
            have h349 : CO D E F := by subst h348; exact h347
            have h350 : NC D E F := «lemma:rightangleNC» D E F h127
            exact nc_co_false h350 h349
          have h352 : BE A M C := h262
          have h353 : BE A E C := h8
          have h354 : ¬(BE E M A) := h313
          have h358 : ¬(BE A E M) := by
            intro h355
            have h356 : BE A M C := h262
            have h357 : BE E M C := «lemma:3.6a» A E M C h355 h356
            exact h343 h357
          have h359 : ¬(BE A M E) := h346
          have h360 : M = E := «axiom:connectivity» A M C E h352 h353 h359 h358
          have h363 : E = F := by
            have hf : (NE E F) → False := by
              intro h361
              have h362 : M = E := h360
              exact h351 h362
            exact Classical.byContradiction hf
          exact h363
        · obtain ⟨M, h146⟩ := id h145
          have h147 : BE F M B := h146.1
          have h148 : CO A C M := h146.2.1
          have h149 : EE F M F M := «cn:congruencereflexive» F M
          have h150 : LT F M F B := ⟨M, h147, h149⟩
          have h151 : LT F M F A := «lemma:lessthancongruence» F M F B F A h150 h66
          have h152 : (M = F) ∨ (LT F M F A) := Or.inr (h151)
          have h153 : IC M J := ⟨F, F, A, h1, Or.inr (h151)⟩
          have h154 : BE A M C := «lemma:III.02converse» J F F A A C M h1 h136 h139 h141 h137 h148 h153
          have h247 : E = F := by
            have hf : (NE E F) → False := by
              intro h155
              have h156 : BE B M F := «axiom:betweennesssymmetry» F M B h147
              have h158 : B = B := «cn:equalityreflexive» B
              have h159 : NE B E := («lemma:betweennotequal» B E D h9).2.1
              have h160 : NE E B := «lemma:inequalitysymmetric» B E h159
              have h161 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h158)) h160
              have h162 : F = F := «cn:equalityreflexive» F
              have h163 : M = M := «cn:equalityreflexive» M
              have h164 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h162)) h155
              have h165 : NE A B := («lemma:NCdistinct» A B C h12).1
              have h166 : NE E A := «lemma:inequalitysymmetric» A E h135
              have h167 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
              have h168 : CO E A C := («lemma:collinearorder» A E C h167).1
              have h172 : NC B E A := by
                have hf : (CO B E A) → False := by
                  intro h169
                  have h170 : CO E A B := («lemma:collinearorder» B E A h169).2.1
                  have h171 : CO A B C := «lemma:collinear4» E A B C h170 h168 h166
                  exact nc_co_false h12 h171
                exact nc_of_not_co hf
              have h173 : EE E F E F := «cn:congruencereflexive» E F
              have h174 : EE E M E M := «cn:congruencereflexive» E M
              have h175 : EE F M F M := «cn:congruencereflexive» F M
              have h176 : NC A F C := («lemma:NCorder» A C F h65).2.2.2.1
              have h177 : CO A C E := («lemma:collinearorder» E A C h168).2.1
              have h178 : A = A := «cn:equalityreflexive» A
              have h179 : CO A C A := Or.inr (Or.inl h178)
              have h180 : NC A E F := «lemma:NChelper» A C F A E h65 h179 h177 h135
              have h181 : NC F E A := («lemma:NCorder» A E F h180).2.2.2.2
              have h182 : BE F M B := «axiom:betweennesssymmetry» B M F h156
              have h202 : ¬(BE E M A) := by
                intro h183
                have h184 : NE E A := («lemma:betweennotequal» C E A h129).1
                have h185 : NE E M := («lemma:betweennotequal» E M A h183).2.1
                have h186 : RA E A M := «lemma:ray4» E M A (Or.inl h183) h184
                have h187 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl h163)) h185
                have h188 : EA F E A F E M := ⟨F, M, F, M, h164, h186, h164, h187, h173, h174, h175, h181⟩
                have h189 : F = F := «cn:equalityreflexive» F
                have h190 : NE A E := («lemma:betweennotequal» A E C h8).2.1
                have h191 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h189)) h155
                have h192 : AO F E A F E B := ⟨F, M, B, h182, h191, h161, h188⟩
                have h193 : EA F E A A E F := «lemma:ABCequalsCBA» F E A h181
                have h194 : NC B E F := «lemma:rightangleNC» B E F h118
                have h195 : EA B E F F E B := «lemma:ABCequalsCBA» B E F h194
                have h196 : EA A E F F E A := «lemma:ABCequalsCBA» A E F h180
                have h197 : AO F E A B E F := «lemma:angleorderrespectscongruence» F E A F E B B E F h192 h195
                have h198 : AO A E F B E F := «lemma:angleorderrespectscongruence2» F E A B E F A E F h197 h196
                have h199 : EA A E F B E F := «lemma:equalanglessymmetric» B E F A E F h133
                have h200 : AO A E F A E F := «lemma:angleorderrespectscongruence» A E F B E F A E F h198 h199
                have h201 : ¬(AO A E F A E F) := «lemma:angletrichotomy» A E F A E F h200
                exact h201 h200
              have h203 : NC C A F := («lemma:NCorder» A C F h65).1
              have h204 : CO C A E := («lemma:collinearorder» A C E h177).1
              have h205 : C = C := «cn:equalityreflexive» C
              have h206 : CO C A C := Or.inr (Or.inl h205)
              have h207 : NE E C := («lemma:betweennotequal» A E C h8).1
              have h208 : NE C E := «lemma:inequalitysymmetric» E C h207
              have h209 : NC C E F := «lemma:NChelper» C A F C E h203 h206 h204 h208
              have h210 : NC F E C := («lemma:NCorder» C E F h209).2.2.2.2
              have h229 : ¬(BE E M C) := by
                intro h211
                have h212 : NE E C := («lemma:betweennotequal» A E C h8).1
                have h213 : NE E M := («lemma:betweennotequal» E M C h211).2.1
                have h214 : RA E C M := «lemma:ray4» E M C (Or.inl h211) h212
                have h215 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl h163)) h213
                have h216 : EA F E C F E M := ⟨F, M, F, M, h164, h214, h164, h215, h173, h174, h175, h210⟩
                have h217 : F = F := «cn:equalityreflexive» F
                have h218 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h217)) h155
                have h219 : AO F E C F E B := ⟨F, M, B, h182, h218, h161, h216⟩
                have h220 : EA F E C C E F := «lemma:ABCequalsCBA» F E C h210
                have h221 : NC B E F := «lemma:rightangleNC» B E F h118
                have h222 : EA B E F F E B := «lemma:ABCequalsCBA» B E F h221
                have h223 : EA C E F F E C := «lemma:ABCequalsCBA» C E F h209
                have h224 : AO F E C B E F := «lemma:angleorderrespectscongruence» F E C F E B B E F h219 h222
                have h225 : AO C E F B E F := «lemma:angleorderrespectscongruence2» F E C B E F C E F h224 h223
                have h226 : EA C E F B E F := «lemma:equalanglessymmetric» B E F C E F h134
                have h227 : AO C E F C E F := «lemma:angleorderrespectscongruence» C E F B E F C E F h225 h226
                have h228 : ¬(AO C E F C E F) := «lemma:angletrichotomy» C E F C E F h227
                exact h228 h227
              have h232 : ¬(BE A M E) := by
                intro h230
                have h231 : BE E M A := «axiom:betweennesssymmetry» A M E h230
                exact h202 h231
              have h233 : CO B M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h156))))
              have h237 : NE M E := by
                intro h234
                have h235 : CO B E F := by subst h234; exact h233
                have h236 : NC B E F := «lemma:rightangleNC» B E F h118
                exact nc_co_false h236 h235
              have h238 : BE A M C := h154
              have h239 : BE A E C := h8
              have h240 : ¬(BE E M A) := h202
              have h244 : ¬(BE A E M) := by
                intro h241
                have h242 : BE A M C := h154
                have h243 : BE E M C := «lemma:3.6a» A E M C h241 h242
                exact h229 h243
              have h245 : ¬(BE A M E) := h232
              have h246 : M = E := «axiom:connectivity» A M C E h238 h239 h245 h244
              exact h237 h246
            exact Classical.byContradiction hf
          exact h247
      exact h20 h365
    exact Classical.byContradiction hf
  exact h366

end Euclid
