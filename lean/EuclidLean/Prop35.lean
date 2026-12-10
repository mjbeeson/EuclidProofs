import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7b
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelPasch
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_trichotomy2
import EuclidLean.Prop34
import EuclidLean.Prop35A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:35» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : CO A D E) (h4 : CO A D F) :
    EF A B C D E B C F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : (PR E B C F) ∧ (PR E F B C) := h2
  have h7 : PR A B C D := h5.1
  have h8 : PR A D B C := h5.2
  have h9 : PR E B C F := h6.1
  have h10 : PR E F B C := h6.2
  have h11 : PR A B D C := («lemma:parallelflip» A B C D h7).2.1
  have h12 : PR E B F C := («lemma:parallelflip» E B C F h9).2.1
  have h13 : PR F C E B := «lemma:parallelsymmetric» E B F C h12
  have h14 : EE A D B C := («proposition:34» A B C D h1).1
  have h15 : EE E F B C := («proposition:34» E B C F h2).1
  have h16 : EE B C E F := «lemma:congruencesymmetric» E F B C h15
  have h17 : EE A D E F := «lemma:congruencetransitive» A D B C E F h14 h16
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h18'⟩ := id h8
  have h18 : NE A D := h18'.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h19'⟩ := id h10
  have h19 : NE E F := h19'.1
  have h20 : NE D A := «lemma:inequalitysymmetric» A D h18
  have h382 : EF A B C D E B C F := by
    have hf : (¬(EF A B C D E B C F)) → False := by
      intro h21
      have h30 : ¬(BE A D F) := by
        intro h22
        have h23 : CO A D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
        have h24 : CO A D E := h3
        have h25 : CO D A F := («lemma:collinearorder» A D F h23).1
        have h26 : CO D A E := («lemma:collinearorder» A D E h24).1
        have h27 : CO A F E := «lemma:collinear4» D A F E h25 h26 h20
        have h28 : CO A E F := («lemma:collinearorder» A F E h27).2.2.2.1
        have h29 : EF A B C D E B C F := «proposition:35A» A B C D E F h1 h2 h22 h28
        exact h21 h29
      have h77 : ¬(BE A D E) := by
        intro h31
        obtain ⟨H, h32⟩ := «lemma:parallelPasch» A B C D E h1 h31
        have h33 : BE B H E := h32.1
        have h34 : BE C H D := h32.2
        have h35 : BE D H C := «axiom:betweennesssymmetry» C H D h34
        have h36 : CO B H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h33))))
        have h37 : CO B E H := («lemma:collinearorder» B H E h36).2.2.2.1
        have h38 : NC A D B := («lemma:parallelNC» A D B C h8).1
        have h39 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h31))))
        have h40 : D = D := «cn:equalityreflexive» D
        have h41 : CO A D D := Or.inr (Or.inr (Or.inl h40))
        have h42 : NE D E := («lemma:betweennotequal» A D E h31).1
        have h43 : NC D E B := «lemma:NChelper» A D B D E h38 h41 h39 h42
        have h44 : NC B E D := («lemma:NCorder» D E B h43).2.2.2.2
        have h45 : (BE D H C) ∧ (CO B E H) ∧ (NC B E D) := ⟨h35, h37, h44⟩
        have h46 : OS D B E C := ⟨H, h35, h37, h44⟩
        have h47 : OS C B E D := «lemma:oppositesidesymmetric» D B E C h46
        have h48 : PR F C B E := («lemma:parallelflip» F C E B h13).2.1
        have h49 : PR B E F C := «lemma:parallelsymmetric» F C B E h48
        have h50 : TP B E F C := «lemma:paralleldef2B» B E F C h49
        have h51 : SS F C B E := h50.2.2.2
        have h52 : OS F B E D := «lemma:planeseparation» F C B E D h51 h47
        obtain ⟨e, h53⟩ := id h52
        have h54 : BE F e D := h53.1
        have h55 : NE F D := («lemma:betweennotequal» F e D h54).2.2
        have h56 : CO F e D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
        have h71 : e = E := by
          have hf : (NE e E) → False := by
            intro h57
            have h58 : CO B E e := h53.2.1
            have h59 : CO A D E := h3
            have h60 : CO A D F := h4
            have h61 : NE A D := («lemma:betweennotequal» A D E h31).2.1
            have h62 : CO D E F := «lemma:collinear4» A D E F h59 h60 h61
            have h63 : CO F D E := («lemma:collinearorder» D E F h62).2.2.1
            have h64 : CO F D e := («lemma:collinearorder» F e D h56).2.2.2.1
            have h65 : CO D E e := «lemma:collinear4» F D E e h63 h64 h55
            have h66 : CO e E D := («lemma:collinearorder» D E e h65).2.2.2.2
            have h67 : CO e E B := («lemma:collinearorder» B E e h58).2.2.2.2
            have h68 : CO E D B := «lemma:collinear4» e E D B h66 h67 h57
            have h69 : CO B E D := («lemma:collinearorder» E D B h68).2.2.1
            have h70 : NC B E D := h44
            exact nc_co_false h70 h69
          exact Classical.byContradiction hf
        have h72 : BE F E D := by subst h71; exact h54
        have h73 : BE D E F := «axiom:betweennesssymmetry» F E D h72
        have h74 : BE A D E := h31
        have h75 : BE A D F := «lemma:3.7b» A D E F h74 h73
        have h76 : ¬(BE A D F) := h30
        exact h76 h75
      have h78 : PR B A D C := («lemma:parallelflip» A B D C h11).1
      have h79 : PR D C B A := «lemma:parallelsymmetric» B A D C h78
      have h80 : PR D A C B := («lemma:parallelflip» A D B C h8).2.2
      have h81 : PG D C B A := ⟨h79, h80⟩
      have h82 : PR B E F C := («lemma:parallelflip» E B F C h12).1
      have h83 : PR F C B E := «lemma:parallelsymmetric» B E F C h82
      have h84 : PR F E C B := («lemma:parallelflip» E F B C h10).2.2
      have h85 : PG F C B E := ⟨h83, h84⟩
      have h98 : ¬(BE E A D) := by
        intro h86
        have h87 : BE D A E := «axiom:betweennesssymmetry» E A D h86
        have h88 : CO D A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h87))))
        have h89 : CO A D E := («lemma:collinearorder» D A E h88).1
        have h90 : NE A D := («lemma:betweennotequal» E A D h86).1
        have h91 : CO D E F := «lemma:collinear4» A D E F h89 h4 h90
        have h92 : CO D F E := («lemma:collinearorder» D E F h91).2.2.2.1
        have h93 : EF D C B A F C B E := «proposition:35A» D C B A F E h81 h85 h87 h92
        have h94 : EF D C B A E B C F := («axiom:EFpermutation» D C B A F C B E h93).2.1
        have h95 : EF E B C F D C B A := «axiom:EFsymmetric» D C B A E B C F h94
        have h96 : EF E B C F A B C D := («axiom:EFpermutation» E B C F D C B A h95).2.1
        have h97 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h96
        exact h21 h97
      have h146 : ¬(BE D A F) := by
        intro h99
        obtain ⟨H, h100⟩ := «lemma:parallelPasch» D C B A F h81 h99
        have h101 : BE C H F := h100.1
        have h102 : BE B H A := h100.2
        have h103 : BE A H B := «axiom:betweennesssymmetry» B H A h102
        have h104 : CO C H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h101))))
        have h105 : CO C F H := («lemma:collinearorder» C H F h104).2.2.2.1
        have h106 : NC D A C := («lemma:parallelNC» D A C B h80).1
        have h107 : CO D A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h99))))
        have h108 : A = A := «cn:equalityreflexive» A
        have h109 : CO D A A := Or.inr (Or.inr (Or.inl h108))
        have h110 : NE A F := («lemma:betweennotequal» D A F h99).1
        have h111 : NC A F C := «lemma:NChelper» D A C A F h106 h109 h107 h110
        have h112 : NC C F A := («lemma:NCorder» A F C h111).2.2.2.2
        have h113 : (BE A H B) ∧ (CO C F H) ∧ (NC C F A) := ⟨h103, h105, h112⟩
        have h114 : OS A C F B := ⟨H, h103, h105, h112⟩
        have h115 : OS B C F A := «lemma:oppositesidesymmetric» A C F B h114
        have h116 : PR E B C F := («lemma:parallelflip» E B F C h12).2.1
        have h117 : PR C F E B := «lemma:parallelsymmetric» E B C F h116
        have h118 : TP C F E B := «lemma:paralleldef2B» C F E B h117
        have h119 : SS E B C F := h118.2.2.2
        have h120 : OS E C F A := «lemma:planeseparation» E B C F A h119 h115
        obtain ⟨e, h121⟩ := id h120
        have h122 : BE E e A := h121.1
        have h123 : NE E A := («lemma:betweennotequal» E e A h122).2.2
        have h139 : e = F := by
          have hf : (NE e F) → False := by
            intro h124
            have h125 : CO C F e := h121.2.1
            have h126 : CO D A F := h107
            have h127 : CO D A E := («lemma:collinearorder» A D E h3).1
            have h128 : NE D A := («lemma:betweennotequal» D A F h99).2.1
            have h129 : CO A F E := «lemma:collinear4» D A F E h126 h127 h128
            have h130 : CO E A F := («lemma:collinearorder» A F E h129).2.2.1
            have h131 : CO E e A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h122))))
            have h132 : CO E A e := («lemma:collinearorder» E e A h131).2.2.2.1
            have h133 : CO A F e := «lemma:collinear4» E A F e h130 h132 h123
            have h134 : CO e F A := («lemma:collinearorder» A F e h133).2.2.2.2
            have h135 : CO e F C := («lemma:collinearorder» C F e h125).2.2.2.2
            have h136 : CO F A C := «lemma:collinear4» e F A C h134 h135 h124
            have h137 : CO C F A := («lemma:collinearorder» F A C h136).2.2.1
            have h138 : NC C F A := h112
            exact nc_co_false h138 h137
          exact Classical.byContradiction hf
        have h140 : BE E F A := by subst h139; exact h122
        have h141 : BE A F E := «axiom:betweennesssymmetry» E F A h140
        have h142 : BE D A F := h99
        have h143 : BE D A E := «lemma:3.7b» D A F E h142 h141
        have h144 : BE E A D := «axiom:betweennesssymmetry» D A E h143
        have h145 : ¬(BE E A D) := h98
        exact h145 h144
      have h147 : CO A D F := h4
      have h148 : (A = D) ∨ (A = F) ∨ (D = F) ∨ (BE D A F) ∨ (BE A D F) ∨ (BE A F D) := h147
      have h149 : CO A D E := h3
      have h150 : (A = D) ∨ (A = E) ∨ (D = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := h149
      have h212 : NE A F := by
        intro h151
        have h152 : (F = D) ∨ (F = E) ∨ (D = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := by subst h151; exact h150
        have h211 : NE A F := by
          rcases h152 with h154 | h160 | h166 | h187 | h193 | h198
          · have h155 : A = D := by subst h151; exact h154
            have h158 : NE A F := by
              intro h156
              have h157 : NE A D := h18
              exact h157 h155
            exact h158
          · have h164 : NE A F := by
              intro h161
              have h162 : NE E F := h19
              have h163 : NE F E := «lemma:inequalitysymmetric» E F h162
              exact h163 h160
            exact h164
          · have h185 : NE A F := by
              intro h167
              obtain ⟨p, h168⟩ := «lemma:diagonalsmeet» E B C F h2
              have h169 : BE E p C := h168.1
              have h170 : BE B p F := h168.2
              have h171 : CO E p C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h169))))
              have h172 : CO B p F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h170))))
              have h173 : CO F B p := («lemma:collinearorder» B p F h172).2.2.1
              have h174 : CO E C p := («lemma:collinearorder» E p C h171).2.2.2.1
              have h175 : NC E F C := («lemma:parallelNC» E B F C h12).2.1
              have h176 : NE E C := («lemma:NCdistinct» E F C h175).2.2.1
              have h177 : NC E F B := («lemma:parallelNC» E F B C h10).1
              have h178 : NE F B := («lemma:NCdistinct» E F B h177).2.1
              have h179 : (NE E C) ∧ (NE F B) ∧ (CO E C p) ∧ (CO F B p) := ⟨h176, h178, h174, h173⟩
              have h180 : ME E C F B := ⟨p, h176, h178, h174, h173⟩
              have h181 : ME D C F B := by subst h166; exact h180
              have h182 : ME D C A B := by subst h151; exact h181
              have h183 : PR D C A B := «lemma:parallelsymmetric» A B D C h11
              obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h184'⟩ := id h183
              have h184 : ¬(ME D C A B) := h184'.2.2.2.2.2.2.2.2.1
              exact h184 h182
            exact h185
          · have h191 : NE A F := by
              intro h188
              have h189 : BE E A D := «axiom:betweennesssymmetry» D A E h187
              have h190 : ¬(BE E A D) := h98
              exact h190 h189
            exact h191
          · have h196 : NE A F := by
              intro h194
              have h195 : ¬(BE A D E) := h77
              exact h195 h193
            exact h196
          · have h209 : NE A F := by
              intro h199
              have h200 : EE A E A E := «cn:congruencereflexive» A E
              have h201 : EE F E A E := by subst h151; exact h200
              have h202 : EE A E F E := «lemma:congruencesymmetric» F E A E h201
              have h203 : LT F E A D := ⟨E, h198, h202⟩
              have h204 : EE A D E F := h17
              have h205 : LT F E E F := «lemma:lessthancongruence» F E A D E F h203 h204
              have h206 : EE E F F E := «cn:equalityreverse» E F
              have h207 : LT F E F E := «lemma:lessthancongruence» F E E F F E h205 h206
              have h208 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h207
              exact h208 h207
            exact h209
        exact h211 h151
      have h273 : NE D F := by
        intro h213
        have h214 : (A = F) ∨ (A = E) ∨ (F = E) ∨ (BE D A E) ∨ (BE A D E) ∨ (BE A E D) := by subst h213; exact h150
        have h272 : NE D F := by
          rcases h214 with h216 | h221 | h239 | h245 | h251 | h256
          · have h219 : NE D F := by
              intro h217
              have h218 : NE A F := h212
              exact h218 h216
            exact h219
          · have h237 : NE D F := by
              intro h222
              obtain ⟨M, h223⟩ := «lemma:diagonalsmeet» A B C D h1
              have h224 : BE A M C := h223.1
              have h225 : BE B M D := h223.2
              have h233 : NC A B C := by
                have hf : (CO A B C) → False := by
                  intro h226
                  have h227 : C = C := «cn:equalityreflexive» C
                  have h228 : CO C D C := Or.inr (Or.inl h227)
                  obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h229'⟩ := id h11
                  have h229 : NE A B := h229'.1
                  obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h230'⟩ := id h7
                  have h230 : NE C D := h230'.2.1
                  have h231 : ME A B C D := ⟨C, h229, h230, h226, h228⟩
                  obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h232'⟩ := id h7
                  have h232 : ¬(ME A B C D) := h232'.2.2.2.2.2.2.2.2.1
                  exact h232 h231
                exact nc_of_not_co hf
              have h234 : EF A B C D A B C D := «lemma:EFreflexive» A M C B D h224 h225 h233
              have h235 : EF A B C D E B C D := by subst h221; exact h234
              have h236 : EF A B C D E B C F := by subst h213; exact h235
              exact h21 h236
            exact h237
          · have h243 : NE D F := by
              intro h240
              have h241 : F = E := h239
              have h242 : E = F := «lemma:equalitysymmetric» F E h241
              exact h19 h242
            exact h243
          · have h249 : NE D F := by
              intro h246
              have h247 : BE E A D := «axiom:betweennesssymmetry» D A E h245
              have h248 : ¬(BE E A D) := h98
              exact h248 h247
            exact h249
          · have h254 : NE D F := by
              intro h252
              have h253 : ¬(BE A D E) := h77
              exact h253 h251
            exact h254
          · have h270 : NE D F := by
              intro h257
              have h258 : BE D E A := «axiom:betweennesssymmetry» A E D h256
              have h259 : EE D E D E := «cn:congruencereflexive» D E
              have h260 : LT D E D A := ⟨E, h258, h259⟩
              have h261 : EE D E F E := by subst h213; exact h259
              have h262 : LT F E D A := «lemma:lessthancongruence2» D E D A F E h260 h261
              have h263 : EE F E E F := «cn:equalityreverse» F E
              have h264 : LT E F D A := «lemma:lessthancongruence2» F E D A E F h262 h263
              have h265 : EE D A A D := «cn:equalityreverse» D A
              have h266 : LT E F A D := «lemma:lessthancongruence» E F D A A D h264 h265
              have h267 : EE A D E F := h17
              have h268 : LT E F E F := «lemma:lessthancongruence» E F A D E F h266 h267
              have h269 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h268
              exact h269 h268
            exact h270
        exact h272 h213
      have h303 : BE A F D := by
        rcases h148 with h275 | h280 | h285 | h290 | h295 | h300
        · have h278 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h276
              have h277 : NE A D := h18
              exact h277 h275
            exact Classical.byContradiction hf
          exact h278
        · have h283 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h281
              have h282 : NE A F := h212
              exact h282 h280
            exact Classical.byContradiction hf
          exact h283
        · have h288 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h286
              have h287 : NE D F := h273
              exact h287 h285
            exact Classical.byContradiction hf
          exact h288
        · have h293 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h291
              have h292 : ¬(BE D A F) := h146
              exact h292 h290
            exact Classical.byContradiction hf
          exact h293
        · have h298 : BE A F D := by
            have hf : (¬(BE A F D)) → False := by
              intro h296
              have h297 : ¬(BE A D F) := h30
              exact h297 h295
            exact Classical.byContradiction hf
          exact h298
        · have h301 : BE A F D := h300
          exact h301
      have h346 : BE A E D := by
        rcases h150 with h305 | h310 | h321 | h332 | h338 | h343
        · have h308 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h306
              have h307 : NE A D := h18
              exact h307 h305
            exact Classical.byContradiction hf
          exact h308
        · have h319 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h311
              have h312 : BE A F D := h303
              have h313 : EE A F A F := «cn:congruencereflexive» A F
              have h314 : EE A F E F := by subst h310; exact h313
              have h315 : LT E F A D := ⟨F, h312, h314⟩
              have h316 : EE A D E F := h17
              have h317 : LT E F E F := «lemma:lessthancongruence» E F A D E F h315 h316
              have h318 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h317
              exact h318 h317
            exact Classical.byContradiction hf
          exact h319
        · have h330 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h322
              have h323 : BE D F A := «axiom:betweennesssymmetry» A F D h303
              have h324 : EE D F D F := «cn:congruencereflexive» D F
              have h325 : LT D F D A := ⟨F, h323, h324⟩
              have h326 : LT E F D A := by subst h321; exact h325
              have h327 : EE D A E F := («lemma:congruenceflip» A D E F h17).2.1
              have h328 : LT E F E F := «lemma:lessthancongruence» E F D A E F h326 h327
              have h329 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h328
              exact h329 h328
            exact Classical.byContradiction hf
          exact h330
        · have h336 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h333
              have h334 : BE E A D := «axiom:betweennesssymmetry» D A E h332
              have h335 : ¬(BE E A D) := h98
              exact h335 h334
            exact Classical.byContradiction hf
          exact h336
        · have h341 : BE A E D := by
            have hf : (¬(BE A E D)) → False := by
              intro h339
              have h340 : ¬(BE A D E) := h77
              exact h340 h338
            exact Classical.byContradiction hf
          exact h341
        · have h344 : BE A E D := h343
          exact h344
      have h362 : ¬(BE A E F) := by
        intro h347
        have h348 : BE E F D := «lemma:3.6a» A E F D h347 h303
        have h349 : EE E F E F := «cn:congruencereflexive» E F
        have h350 : LT E F E D := ⟨F, h348, h349⟩
        have h351 : BE A E D := h346
        have h352 : BE D E A := «axiom:betweennesssymmetry» A E D h351
        have h353 : EE D E D E := «cn:congruencereflexive» D E
        have h354 : LT D E D A := ⟨E, h352, h353⟩
        have h355 : EE E D D E := «cn:equalityreverse» E D
        have h356 : LT E F D E := «lemma:lessthancongruence» E F E D D E h350 h355
        have h357 : LT E F D A := «lemma:lessthantransitive» E F D E D A h356 h354
        have h358 : EE D A A D := «cn:equalityreverse» D A
        have h359 : LT E F A D := «lemma:lessthancongruence» E F D A A D h357 h358
        have h360 : LT E F E F := «lemma:lessthancongruence» E F A D E F h359 h17
        have h361 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h360
        exact h361 h360
      have h379 : ¬(BE A F E) := by
        intro h363
        have h364 : BE F E D := «lemma:3.6a» A F E D h363 h346
        have h365 : EE F E F E := «cn:congruencereflexive» F E
        have h366 : LT F E F D := ⟨E, h364, h365⟩
        have h367 : BE A F D := h303
        have h368 : BE D F A := «axiom:betweennesssymmetry» A F D h367
        have h369 : EE D F D F := «cn:congruencereflexive» D F
        have h370 : LT D F D A := ⟨F, h368, h369⟩
        have h371 : EE F D D F := «cn:equalityreverse» F D
        have h372 : LT F E D F := «lemma:lessthancongruence» F E F D D F h366 h371
        have h373 : LT F E D A := «lemma:lessthantransitive» F E D F D A h372 h370
        have h374 : EE D A A D := «cn:equalityreverse» D A
        have h375 : LT F E A D := «lemma:lessthancongruence» F E D A A D h373 h374
        have h376 : EE A D F E := («lemma:congruenceflip» A D E F h17).2.2
        have h377 : LT F E F E := «lemma:lessthancongruence» F E A D F E h375 h376
        have h378 : ¬(LT F E F E) := «lemma:trichotomy2» F E F E h377
        exact h378 h377
      have h380 : E = F := «axiom:connectivity» A E D F h346 h303 h362 h379
      have h381 : NE E F := h19
      exact h381 h380
    exact Classical.byContradiction hf
  exact h382

end Euclid
