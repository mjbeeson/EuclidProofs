import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_35helper
import EuclidLean.L_EFreflexive
import EuclidLean.L_ETreflexive
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_PGrotate
import EuclidLean.L_PGsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_differenceofparts
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_trapezoiddiagonals
import EuclidLean.Prop04
import EuclidLean.Prop29C
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:35A» (A B C D E F : 𝕄) (h1 : PG A B C D) (h2 : PG E B C F) (h3 : BE A D F) (h4 : CO A E F) :
    EF A B C D E B C F := by
  have h5 : (PR A B C D) ∧ (PR A D B C) := h1
  have h6 : PR A B C D := h5.1
  have h7 : PR A D B C := h5.2
  have h8 : PR A B D C := («lemma:parallelflip» A B C D h6).2.1
  have h9 : EE A D B C := («proposition:34» A B C D h1).1
  have h10 : EE E F B C := («proposition:34» E B C F h2).1
  have h11 : EE B C E F := «lemma:congruencesymmetric» E F B C h10
  have h12 : EE A D E F := «lemma:congruencetransitive» A D B C E F h9 h11
  have h13 : EE E F F E := «cn:equalityreverse» E F
  have h14 : EE A D F E := «lemma:congruencetransitive» A D E F F E h12 h13
  have h15 : EE A D A D := «cn:congruencereflexive» A D
  have h16 : LT A D A F := ⟨D, h3, h15⟩
  have h17 : LT F E A F := «lemma:lessthancongruence2» A D A F F E h16 h14
  have h18 : EE A F F A := «cn:equalityreverse» A F
  have h19 : LT F E F A := «lemma:lessthancongruence» F E A F F A h17 h18
  obtain ⟨e, h20⟩ := id h19
  have h21 : BE F e A := h20.1
  have h22 : EE F e F E := h20.2
  have h23 : NE F A := («lemma:betweennotequal» F e A h21).2.2
  have h24 : RA F A e := «lemma:ray4» F e A (Or.inl h21) h23
  have h25 : BE A E F := «lemma:35helper» A B C D E F h1 h2 h3 h4
  have h26 : BE F E A := «axiom:betweennesssymmetry» A E F h25
  have h27 : RA F A E := «lemma:ray4» F E A (Or.inl h26) h23
  have h28 : e = E := «lemma:layoffunique» F A e E h24 h27 h22
  have h29 : BE F E A := by subst h28; exact h21
  have h30 : BE A E F := «axiom:betweennesssymmetry» F E A h29
  have h31 : PR D C A B := «lemma:parallelsymmetric» A B D C h8
  have h32 : BE F D A := «axiom:betweennesssymmetry» A D F h3
  have h33 : TP A D B C := «lemma:paralleldef2B» A D B C h7
  have h34 : SS B C A D := h33.2.2.2
  have h35 : SS C B D A := («lemma:samesidesymmetric» B C A D h34).2.2
  have h36 : EA F D C D A B := («proposition:29C» D C A B F h31 h35 h32).1
  have h37 : D = D := «cn:equalityreflexive» D
  have h38 : C = C := «cn:equalityreflexive» C
  have h39 : B = B := «cn:equalityreflexive» B
  have h40 : A = A := «cn:equalityreflexive» A
  have h41 : NC A D C := («lemma:parallelNC» A B D C h8).2.1
  have h44 : NE A D := by
    intro h42
    have h43 : CO A D C := Or.inl h42
    exact nc_co_false h41 h43
  have h45 : NE A D := («lemma:betweennotequal» A D F h3).2.1
  have h46 : NC A B C := («lemma:parallelNC» A B C D h6).1
  have h49 : NE A B := by
    intro h47
    have h48 : CO A B C := Or.inl h47
    exact nc_co_false h46 h48
  have h50 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h39)) h49
  have h59 : (BE A D E) ∨ (BE A E D) ∨ (D = E) := by
    have hf : (¬((BE A D E) ∨ (BE A E D) ∨ (D = E))) → False := by
      intro h51
      have h52 : (¬(BE A D E)) ∧ (¬(BE A E D)) ∧ (NE D E) := ⟨fun h => h51 (Or.inl h), fun h => h51 (Or.inr (Or.inl h)), fun h => h51 (Or.inr (Or.inr (h)))⟩
      have h53 : ¬(BE A D E) := h52.1
      have h54 : ¬(BE A E D) := h52.2.1
      have h55 : NE D E := h52.2.2
      have h56 : BE A D F := h3
      have h57 : BE A E F := h25
      have h58 : D = E := «axiom:connectivity» A D F E h56 h57 h53 h54
      exact h55 h58
    exact Classical.byContradiction hf
  have h72 : RA A D E := by
    rcases h59 with h61 | h64 | h67
    · have h62 : RA A D E := «lemma:ray4» A E D (Or.inr (Or.inr (h61))) h45
      exact h62
    · have h65 : RA A D E := «lemma:ray4» A E D (Or.inl h64) h45
      exact h65
    · have h68 : NE A D := h44
      have h69 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h37)) h68
      have h70 : RA A D E := by subst h67; exact h69
      exact h70
  have h73 : NC A D B := («lemma:parallelNC» A D B C h7).1
  have h74 : NC D A B := («lemma:NCorder» A D B h73).1
  have h75 : EA D A B D A B := «lemma:equalanglesreflexive» D A B h74
  have h76 : EA D A B E A B := «lemma:equalangleshelper» D A B D A B E B h75 h72 h50
  have h77 : EA F D C E A B := «lemma:equalanglestransitive» F D C D A B E A B h36 h76
  have h78 : EE A B D C := («proposition:34» A B C D h1).2.1
  have h79 : EE D E E D := «cn:equalityreverse» D E
  have h101 : EE A E D F := by
    rcases h59 with h81 | h88 | h96
    · have h83 : BE D E F := «lemma:3.6a» A D E F h81 h30
      have h84 : BE F E D := «axiom:betweennesssymmetry» D E F h83
      have h85 : EE A E F D := «cn:sumofparts» A D F E E D h14 h79 h81 h84
      have h86 : EE A E D F := («lemma:congruenceflip» A E F D h85).2.2
      exact h86
    · have h89 : BE D E A := «axiom:betweennesssymmetry» A E D h88
      have h90 : BE E D F := «lemma:3.6a» A E D F h88 h3
      have h91 : EE A D F E := h14
      have h92 : EE D A E F := («lemma:congruenceflip» A D F E h91).1
      have h93 : EE E A D F := «lemma:differenceofparts» D E E D A F h79 h92 h89 h90
      have h94 : EE A E D F := («lemma:congruenceflip» E A D F h93).2.1
      exact h94
    · have h97 : EE A D E F := h12
      have h98 : EE A E E F := by subst h96; exact h12
      have h99 : EE A E D F := by subst h96; exact h12
      exact h99
  have h102 : EE D F A E := «lemma:congruencesymmetric» A E D F h101
  have h103 : EE D C A B := «lemma:congruencesymmetric» A B D C h78
  have h104 : (EE F C E B) ∧ (EA D F C A E B) ∧ (EA D C F A B E) := «proposition:04» D F A E C B h102 h103 h77
  have h105 : EE F C E B := h104.1
  have h106 : EE F D E A := («lemma:congruenceflip» D F A E h102).1
  have h107 : EA D C F A B E := h104.2.2
  have h108 : EA A B E D C F := «lemma:equalanglessymmetric» D C F A B E h107
  have h109 : NC D C F := «lemma:equalanglesNC» A B E D C F h108
  have h110 : NC F D C := («lemma:NCorder» D C F h109).2.2.1
  have h111 : TR F D C := h110
  have h112 : (EE F D E A) ∧ (EE D C A B) ∧ (EE F C E B) ∧ (TR F D C) := ⟨h106, h103, h105, h111⟩
  have h113 : TC F D C E A B := ⟨h106, h103, h105, h111⟩
  have h114 : ET F D C E A B := «axiom:congruentequal» F D C E A B h113
  have h343 : EF A B C D E B C F := by
    rcases h59 with h116 | h252 | h293
    · have h117 : PG A B C D := h1
      obtain ⟨M, h118⟩ := «lemma:diagonalsmeet» A B C D h117
      have h119 : BE B M D := h118.2
      have h120 : BE D M B := «axiom:betweennesssymmetry» B M D h119
      have h121 : NC A D B := («lemma:parallelNC» A D B C h7).1
      have h122 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
      have h123 : CO A D A := Or.inr (Or.inl h40)
      have h124 : NE A E := («lemma:betweennotequal» A E F h30).2.1
      have h125 : NC A E B := «lemma:NChelper» A D B A E h121 h123 h122 h124
      have h126 : BE B M D := «axiom:betweennesssymmetry» D M B h120
      have h127 : BE A M C := h118.1
      obtain ⟨H, h128⟩ := «postulate:Pasch-outer» B M D A E h126 h116 h125
      have h129 : BE B H E := h128.1
      have h130 : BE A M H := h128.2
      have h131 : CO A M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h130))))
      have h132 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h127))))
      have h133 : NE A M := («lemma:betweennotequal» A M H h130).2.1
      have h134 : NE M A := «lemma:inequalitysymmetric» A M h133
      have h135 : CO M A H := («lemma:collinearorder» A M H h131).1
      have h136 : CO M A C := («lemma:collinearorder» A M C h132).1
      have h137 : CO A H C := «lemma:collinear4» M A H C h135 h136 h134
      have h138 : BE E H B := «axiom:betweennesssymmetry» B H E h129
      have h139 : NE E A := «lemma:inequalitysymmetric» A E h124
      have h142 : NE B C := by
        intro h140
        have h141 : CO A B C := Or.inr (Or.inr (Or.inl h140))
        exact nc_co_false h46 h141
      obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h143'⟩ := id h7
      have h143 : ¬(ME A D B C) := h143'.2.2.2.2.2.2.2.2.1
      have h160 : ¬(ME E A C B) := by
        intro h144
        obtain ⟨q, h145⟩ := id h144
        have h146 : NE E A := h139
        have h147 : NE C B := h145.2.1
        have h148 : NE B C := «lemma:inequalitysymmetric» C B h147
        have h149 : CO E A q := h145.2.2.1
        have h150 : CO C B q := h145.2.2.2
        have h151 : CO B C q := («lemma:collinearorder» C B q h150).1
        have h152 : CO A E q := («lemma:collinearorder» E A q h149).1
        have h153 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
        have h154 : CO E A D := («lemma:collinearorder» A D E h153).2.2.1
        have h155 : CO E A q := («lemma:collinearorder» A E q h152).1
        have h156 : NE A D := («lemma:betweennotequal» A D E h116).2.1
        have h157 : CO A D q := «lemma:collinear4» E A D q h154 h155 h146
        have h158 : (NE A D) ∧ (NE B C) ∧ (CO A D q) ∧ (CO B C q) := ⟨h44, h142, h157, h151⟩
        have h159 : ME A D B C := ⟨q, h156, h148, h157, h151⟩
        exact h143 h159
      have h161 : BE E H B := h138
      have h162 : CO A H C := h137
      have h163 : CO A C H := («lemma:collinearorder» A H C h162).2.2.2.1
      have h164 : CO E A A := Or.inr (Or.inr (Or.inl h40))
      have h165 : CO C C B := Or.inl h38
      have h166 : NE E A := h139
      have h167 : NE A E := h124
      have h168 : NE B C := h142
      have h169 : NE C B := «lemma:inequalitysymmetric» B C h168
      have h170 : BE A H C := «lemma:collinearbetween» E A A C C B H h164 h165 h166 h169 h166 h169 h160 h161 h163
      have h171 : BE C H A := «axiom:betweennesssymmetry» A H C h170
      have h172 : BE E D A := «axiom:betweennesssymmetry» A D E h116
      have h173 : NC A D C := («lemma:parallelNC» A B D C h8).2.1
      have h174 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
      have h175 : NC A E C := «lemma:NChelper» A D C A E h173 h123 h174 h167
      have h176 : NC C A E := («lemma:NCorder» A E C h175).2.2.1
      obtain ⟨G, h177⟩ := «postulate:Pasch-inner» C H A E D h171 h172 h176
      have h178 : BE E G H := h177.2
      have h179 : BE E H B := h138
      have h180 : BE E G B := «lemma:3.6b» E G H B h178 h179
      have h181 : BE E G H := h177.2
      have h182 : BE E H B := h138
      have h183 : BE E G B := «lemma:3.6b» E G H B h181 h182
      have h184 : CO E G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h183))))
      have h200 : NC D E G := by
        have hf : (CO D E G) → False := by
          intro h185
          have h186 : CO G E D := («lemma:collinearorder» D E G h185).2.2.2.2
          have h187 : CO G E B := («lemma:collinearorder» E G B h184).1
          have h188 : NE E G := («lemma:betweennotequal» E G B h183).2.1
          have h189 : NE G E := «lemma:inequalitysymmetric» E G h188
          have h190 : CO E D B := «lemma:collinear4» G E D B h186 h187 h189
          have h191 : CO B C B := Or.inr (Or.inl h39)
          have h192 : CO E D A := («lemma:collinearorder» A D E h174).2.2.2.2
          have h193 : CO E D D := Or.inr (Or.inr (Or.inl h37))
          have h194 : NE D E := («lemma:betweennotequal» A D E h116).1
          have h195 : NE E D := «lemma:inequalitysymmetric» D E h194
          have h196 : CO A D B := «lemma:collinear5» E D A D B h195 h192 h193 h190
          have h197 : (NE A D) ∧ (NE B C) ∧ (CO A D B) ∧ (CO B C B) := ⟨h44, h142, h196, h191⟩
          have h198 : ME A D B C := ⟨B, h45, h168, h196, h191⟩
          have h199 : ¬(ME A D B C) := h143
          exact h199 h198
        exact nc_of_not_co hf
      have h201 : TR D E G := h200
      have h202 : ET D E G D E G := «lemma:ETreflexive» D E G h201
      have h203 : ET D E G E D G := («axiom:ETpermutation» D E G D E G h202).2.2.1
      have h204 : ET F D C E A B := h114
      have h205 : ET F D C A E B := («axiom:ETpermutation» F D C E A B h204).2.2.1
      have h206 : ET A E B F D C := «axiom:ETsymmetric» F D C A E B h205
      have h207 : BE B G E := «axiom:betweennesssymmetry» E G B h183
      have h208 : BE C G D := h177.1
      have h209 : BE A D E := h116
      have h210 : BE D E F := «lemma:3.6a» A D E F h209 h30
      have h211 : BE F E D := «axiom:betweennesssymmetry» D E F h210
      have h212 : EF A D G B F E G C := «axiom:cutoff1» A D E F E D B G C G h209 h211 h207 h208 h203 h206
      have h213 : NC D E G := h200
      have h214 : NC E G D := («lemma:NCorder» D E G h213).2.1
      have h215 : CO E G B := h184
      have h216 : G = G := «cn:equalityreflexive» G
      have h217 : CO E G G := Or.inr (Or.inr (Or.inl h216))
      have h218 : NE G B := («lemma:betweennotequal» E G B h183).1
      have h219 : NE B G := «lemma:inequalitysymmetric» G B h218
      have h220 : NC B G D := «lemma:NChelper» E G D B G h214 h215 h217 h219
      have h221 : NC D G B := («lemma:NCorder» B G D h220).2.2.2.2
      have h222 : CO C G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h208))))
      have h223 : CO D G C := («lemma:collinearorder» C G D h222).2.2.2.2
      have h224 : CO D G G := Or.inr (Or.inr (Or.inl h216))
      have h225 : NE C G := («lemma:betweennotequal» C G D h208).2.1
      have h226 : NC C G B := «lemma:NChelper» D G B C G h221 h223 h224 h225
      have h227 : NC G C B := («lemma:NCorder» C G B h226).1
      have h228 : TR G C B := h227
      have h229 : ET G C B G C B := «lemma:ETreflexive» G C B h228
      have h230 : ET G C B G B C := («axiom:ETpermutation» G C B G C B h229).2.1
      have h231 : EF A D G B F E G C := h212
      have h232 : BE C G D := h177.1
      have h233 : BE D G C := «axiom:betweennesssymmetry» C G D h232
      have h234 : PG B C D A := «lemma:PGrotate» A B C D h117
      have h235 : PG D A B C := «lemma:PGsymmetric» B C D A h234
      have h236 : PG A D C B := «lemma:PGflip» D A B C h235
      obtain ⟨q, h237⟩ := «lemma:diagonalsmeet» A D C B h236
      have h238 : BE A q C := h237.1
      have h239 : BE D q B := h237.2
      have h240 : PG B C F E := «lemma:PGrotate» E B C F h2
      have h241 : PG C F E B := «lemma:PGrotate» B C F E h240
      have h242 : PG F E B C := «lemma:PGrotate» C F E B h241
      obtain ⟨m, h243⟩ := «lemma:diagonalsmeet» F E B C h242
      have h244 : BE F m B := h243.1
      have h245 : BE E m C := h243.2
      have h246 : EF A D C B F E B C := «axiom:paste2» D G C E G B B C A F q m h233 h183 h230 h231 h238 h239 h244 h245
      have h247 : EF A D C B E B C F := («axiom:EFpermutation» A D C B F E B C h246).1
      have h248 : EF E B C F A D C B := «axiom:EFsymmetric» A D C B E B C F h247
      have h249 : EF E B C F A B C D := («axiom:EFpermutation» E B C F A D C B h248).2.2.2.2.2.2
      have h250 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h249
      exact h250
    · have h253 : ET F D C E A B := h114
      have h254 : ET E A B F D C := «axiom:ETsymmetric» F D C E A B h253
      have h255 : ET E A B D F C := («axiom:ETpermutation» E A B F D C h254).2.2.1
      obtain ⟨H, h256⟩ := «lemma:trapezoiddiagonals» A B C D E h1 h252
      have h257 : BE B H D := h256.1
      have h258 : BE C H E := h256.2
      have h259 : BE E H C := «axiom:betweennesssymmetry» C H E h258
      have h273 : NC B E D := by
        have hf : (CO B E D) → False := by
          intro h260
          have h261 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h252))))
          have h262 : CO E D A := («lemma:collinearorder» A E D h261).2.1
          have h263 : CO E D B := («lemma:collinearorder» B E D h260).2.1
          have h264 : NE E D := («lemma:betweennotequal» A E D h252).1
          have h265 : CO D A B := «lemma:collinear4» E D A B h262 h263 h264
          have h266 : CO A D B := («lemma:collinearorder» D A B h265).1
          have h267 : B = B := «cn:equalityreflexive» B
          have h268 : CO B C B := Or.inr (Or.inl h267)
          obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h269'⟩ := id h7
          have h269 : NE A D := h269'.1
          obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h270'⟩ := id h7
          have h270 : NE B C := h270'.2.1
          have h271 : ME A D B C := ⟨B, h269, h270, h266, h268⟩
          obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h272'⟩ := id h7
          have h272 : ¬(ME A D B C) := h272'.2.2.2.2.2.2.2.2.1
          exact h272 h271
        exact nc_of_not_co hf
      have h274 : EF B E D C B E D C := «lemma:EFreflexive» B H D E C h257 h259 h273
      have h275 : EF B E D C C D E B := («axiom:EFpermutation» B E D C B E D C h274).2.1
      have h276 : EF C D E B B E D C := «axiom:EFsymmetric» B E D C C D E B h275
      have h277 : BE D E A := «axiom:betweennesssymmetry» A E D h252
      have h278 : BE E D F := «lemma:3.6a» A E D F h252 h3
      have h279 : PG C D A B := «lemma:PGsymmetric» A B C D h1
      obtain ⟨p, h280⟩ := «lemma:diagonalsmeet» C D A B h279
      have h281 : BE C p A := h280.1
      have h282 : BE D p B := h280.2
      have h283 : PG B E F C := «lemma:PGflip» E B C F h2
      obtain ⟨m, h284⟩ := «lemma:diagonalsmeet» B E F C h283
      have h285 : BE B m F := h284.1
      have h286 : BE E m C := h284.2
      have h287 : EF C D A B B E F C := «axiom:paste2» D E A E D F B C C B p m h277 h278 h255 h276 h281 h282 h285 h286
      have h288 : EF C D A B E B C F := («axiom:EFpermutation» C D A B B E F C h287).2.2.2.1
      have h289 : EF E B C F C D A B := «axiom:EFsymmetric» C D A B E B C F h288
      have h290 : EF E B C F A B C D := («axiom:EFpermutation» E B C F C D A B h289).2.2.1
      have h291 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h290
      exact h291
    · have h294 : ET F D C E A B := h114
      have h295 : ET F D C B E A := («axiom:ETpermutation» F D C E A B h294).2.2.2.2
      have h296 : ET B E A F D C := «axiom:ETsymmetric» F D C B E A h295
      have h297 : ET B E A C D F := («axiom:ETpermutation» B E A F D C h296).2.2.2.1
      have h298 : NC D B C := («lemma:parallelNC» A D B C h7).2.2.1
      have h299 : NC E B C := by subst h293; exact h298
      have h300 : NC B E C := («lemma:NCorder» E B C h299).1
      have h301 : TR B E C := h300
      have h302 : ET B E C B E C := «lemma:ETreflexive» B E C h301
      have h303 : ET B E C C E B := («axiom:ETpermutation» B E C B E C h302).2.2.2.1
      have h304 : ET B E C C D B := by subst h293; exact h303
      have h305 : PG A B C E := by subst h293; exact h1
      obtain ⟨M, h306⟩ := «lemma:diagonalsmeet» A B C E h305
      have h307 : BE A M C := h306.1
      have h308 : BE B M E := h306.2
      have h309 : BE E M B := «axiom:betweennesssymmetry» B M E h308
      have h310 : CO E M B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h309))))
      have h311 : CO B E M := («lemma:collinearorder» E M B h310).2.2.1
      have h312 : PR A E B C := h305.2
      have h313 : NC A E B := («lemma:parallelNC» A E B C h312).1
      have h314 : NC B E A := («lemma:NCorder» A E B h313).2.2.2.2
      have h315 : OS A B E C := ⟨M, h307, h311, h314⟩
      have h316 : PG D B C F := by subst h293; exact h2
      have h317 : NC C D F := («lemma:NCorder» D C F h109).1
      obtain ⟨m, h318⟩ := «lemma:diagonalsmeet» D B C F h316
      have h319 : BE D m C := h318.1
      have h320 : BE B m F := h318.2
      have h321 : BE F m B := «axiom:betweennesssymmetry» B m F h320
      have h322 : CO D m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h319))))
      have h323 : CO C D m := («lemma:collinearorder» D m C h322).2.2.1
      have h324 : OS F C D B := ⟨m, h321, h323, h317⟩
      obtain ⟨J, h325⟩ := «lemma:diagonalsmeet» A B C D h1
      have h326 : BE A J C := h325.1
      have h327 : BE B J D := h325.2
      have h328 : BE B J E := by subst h293; exact h327
      obtain ⟨j, h329⟩ := «lemma:diagonalsmeet» E B C F h2
      have h330 : BE E j C := h329.1
      have h331 : BE D j C := by subst h293; exact h330
      have h332 : BE C j D := «axiom:betweennesssymmetry» D j C h331
      have h333 : BE B j F := h329.2
      have h334 : BE F j B := «axiom:betweennesssymmetry» B j F h333
      have h335 : EF B A E C C F D B := «axiom:paste3» B E A C D F C B J j h297 h304 h326 (Or.inl h328) h334 (Or.inl h332)
      have h336 : EF B A E C D B C F := («axiom:EFpermutation» B A E C C F D B h335).2.2.1
      have h337 : EF B A E C E B C F := by subst h293; exact h336
      have h338 : EF E B C F B A E C := «axiom:EFsymmetric» B A E C E B C F h337
      have h339 : EF E B C F A B C E := («axiom:EFpermutation» E B C F B A E C h338).2.2.2.1
      have h340 : EF E B C F A B C D := by subst h293; exact h339
      have h341 : EF A B C D E B C F := «axiom:EFsymmetric» E B C F A B C D h340
      exact h341
  exact h343

end Euclid
