import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray1
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements
import EuclidLean.Prop16

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:27» (A E B C F D : 𝕄) (h1 : BE A E B) (h2 : BE C F D) (h3 : EA A E F E F D) (h4 : OS A E F D) :
    PR A B C D := by
  have h5 : NE A B := («lemma:betweennotequal» A E B h1).2.2
  have h6 : NE C D := («lemma:betweennotequal» C F D h2).2.2
  obtain ⟨H, h7⟩ := id h4
  have h8 : BE A H D := h7.1
  have h9 : CO E F H := h7.2.1
  have h10 : NC E F A := h7.2.2
  have h11 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h12 : NE A E := («lemma:betweennotequal» A E B h1).2.1
  have h13 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h14 : NE F D := («lemma:betweennotequal» C F D h2).1
  have h15 : EA E F D A E F := «lemma:equalanglessymmetric» A E F E F D h3
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h16'⟩ := id h15
  have h16 : NC E F D := h16'.2.2.2.2.2.2.2
  have h17 : NE E F := («lemma:angledistinct» E F D A E F h15).1
  have h18 : NE F E := «lemma:inequalitysymmetric» E F h17
  have h324 : ¬(ME A B C D) := by
    intro h19
    obtain ⟨G, h20⟩ := id h19
    have h21 : CO A B G := h20.2.2.1
    have h22 : CO C D G := h20.2.2.2
    have h23 : CO B A G := («lemma:collinearorder» A B G h21).1
    have h24 : CO B A E := («lemma:collinearorder» A E B h11).2.2.1
    have h25 : NE B A := «lemma:inequalitysymmetric» A B h5
    have h26 : CO A G E := «lemma:collinear4» B A G E h23 h24 h25
    have h27 : CO A E G := («lemma:collinearorder» A G E h26).2.2.2.1
    have h28 : F = F := «cn:equalityreflexive» F
    have h29 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h28)) h17
    have h30 : SU A E F F B := ⟨h29, h1⟩
    have h31 : E = E := «cn:equalityreflexive» E
    have h32 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl h31)) h18
    have h33 : BE D F C := «axiom:betweennesssymmetry» C F D h2
    have h34 : SU D F E E C := ⟨h32, h33⟩
    have h35 : EA E F D D F E := «lemma:ABCequalsCBA» E F D h16
    have h36 : EA A E F D F E := «lemma:equalanglestransitive» A E F E F D D F E h3 h35
    have h37 : EA F E B E F C := «lemma:supplements» A E F D F E F B E C h36 h30 h34
    have h38 : EA B E F C F E := «lemma:equalanglesflip» F E B E F C h37
    have h125 : ¬(BE A E G) := by
      intro h39
      have h41 : E = E := «cn:equalityreflexive» E
      have h42 : CO E F E := Or.inr (Or.inl h41)
      have h43 : BE G E A := «axiom:betweennesssymmetry» A E G h39
      have h44 : NC E F D := h16
      have h45 : CO C D G := h20.2.2.2
      have h46 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h47 : CO C D F := («lemma:collinearorder» C F D h46).2.2.2.1
      have h48 : NE C D := («lemma:betweennotequal» C F D h2).2.2
      have h49 : CO D G F := «lemma:collinear4» C D G F h45 h47 h48
      have h50 : CO G F D := («lemma:collinearorder» D G F h49).2.1
      have h54 : NE F G := by
        intro h51
        have h52 : CO A E F := by subst h51; exact h27
        have h53 : CO E F A := («lemma:collinearorder» A E F h52).2.1
        exact nc_co_false h10 h53
      have h55 : NE G F := «lemma:inequalitysymmetric» F G h54
      have h61 : NC E F G := by
        have hf : (CO E F G) → False := by
          intro h56
          have h57 : CO G F E := («lemma:collinearorder» E F G h56).2.2.2.2
          have h58 : CO F E D := «lemma:collinear4» G F E D h57 h50 h55
          have h59 : CO E F D := («lemma:collinearorder» F E D h58).1
          have h60 : NC E F D := h16
          exact nc_co_false h60 h59
        exact nc_of_not_co hf
      have h62 : BE D H A := «axiom:betweennesssymmetry» A H D h8
      have h63 : CO E F H := h7.2.1
      have h64 : SS D G E F := ⟨A, H, E, h63, h42, h62, h43, h44, h61⟩
      have h65 : SS G D E F := («lemma:samesidesymmetric» D G E F h64).1
      have h66 : F = F := «cn:equalityreflexive» F
      have h67 : CO E F F := Or.inr (Or.inr (Or.inl h66))
      have h68 : NC E F D := h16
      have h69 : BE D F C := «axiom:betweennesssymmetry» C F D h2
      have h70 : OS D E F C := ⟨F, h69, h67, h68⟩
      have h71 : OS G E F C := «lemma:planeseparation» G D E F C h65 h70
      obtain ⟨R, h72⟩ := id h71
      have h73 : BE G R C := h72.1
      have h101 : F = R := by
        have hf : (NE F R) → False := by
          intro h74
          have h75 : CO G R C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))
          have h76 : CO C D G := h20.2.2.2
          have h77 : CO C G D := («lemma:collinearorder» C D G h76).2.2.2.1
          have h78 : CO C G R := («lemma:collinearorder» G R C h75).2.2.1
          have h79 : NE G C := («lemma:betweennotequal» G R C h73).2.2
          have h80 : NE C G := «lemma:inequalitysymmetric» G C h79
          have h81 : CO G C R := («lemma:collinearorder» C G R h78).1
          have h82 : CO G C D := («lemma:collinearorder» C G D h77).1
          have h83 : NE G C := «lemma:inequalitysymmetric» C G h80
          have h84 : CO E F R := h72.2.1
          have h85 : NE R F := «lemma:inequalitysymmetric» F R h74
          have h86 : CO C G R := («lemma:collinearorder» G C R h81).1
          have h87 : CO C D F := («lemma:collinearorder» C F D h46).2.2.2.1
          have h88 : CO C D G := h20.2.2.2
          have h89 : CO D F G := «lemma:collinear4» C D F G h87 h88 h48
          have h90 : CO D F C := («lemma:collinearorder» C D F h87).2.1
          have h91 : NE F D := («lemma:betweennotequal» C F D h2).1
          have h92 : NE D F := «lemma:inequalitysymmetric» F D h91
          have h93 : CO F G C := «lemma:collinear4» D F G C h89 h90 h92
          have h94 : CO C G F := («lemma:collinearorder» F G C h93).2.2.2.2
          have h95 : CO C G D := («lemma:collinearorder» G C D h82).1
          have h96 : CO R F D := «lemma:collinear5» C G R F D h80 h86 h94 h95
          have h97 : CO R F E := («lemma:collinearorder» E F R h84).2.2.2.2
          have h98 : CO F D E := «lemma:collinear4» R F D E h96 h97 h85
          have h99 : CO E F D := («lemma:collinearorder» F D E h98).2.2.1
          have h100 : NC E F D := h16
          exact nc_co_false h100 h99
        exact Classical.byContradiction hf
      have h102 : BE G F C := by subst h101; exact h73
      have h106 : NC E G F := by
        have hf : (CO E G F) → False := by
          intro h103
          have h104 : CO E F G := («lemma:collinearorder» E G F h103).2.2.2.1
          have h105 : NC E F G := h61
          exact nc_co_false h105 h104
        exact nc_of_not_co hf
      have h107 : TR E G F := h106
      have h108 : AO G E F E F C := («proposition:16» E G F C h107 h102).1
      have h109 : EA F E B E F C := h37
      have h110 : AO G E F F E B := «lemma:angleorderrespectscongruence» G E F E F C F E B h108 h109
      have h111 : F = F := «cn:equalityreflexive» F
      have h112 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h111)) h17
      have h113 : RA E G B := ⟨A, h1, h39⟩
      have h116 : NC G E F := by
        have hf : (CO G E F) → False := by
          intro h114
          have h115 : CO E G F := («lemma:collinearorder» G E F h114).1
          exact nc_co_false h106 h115
        exact nc_of_not_co hf
      have h117 : EA G E F G E F := «lemma:equalanglesreflexive» G E F h116
      have h118 : EA G E F B E F := «lemma:equalangleshelper» G E F G E F B F h117 h113 h112
      obtain ⟨v5_U, v6_V, v7_u, v8_v, h119'⟩ := id h38
      have h119 : NC B E F := h119'.2.2.2.2.2.2.2
      have h120 : EA B E F F E B := «lemma:ABCequalsCBA» B E F h119
      have h121 : EA G E F F E B := «lemma:equalanglestransitive» G E F B E F F E B h118 h120
      have h122 : EA F E B G E F := «lemma:equalanglessymmetric» G E F F E B h121
      have h123 : AO F E B F E B := «lemma:angleorderrespectscongruence2» G E F F E B F E B h110 h122
      have h124 : ¬(AO F E B F E B) := «lemma:angletrichotomy» F E B F E B h123
      exact h124 h123
    have h205 : ¬(RA E A G) := by
      intro h126
      have h127 : F = F := «cn:equalityreflexive» F
      have h128 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h127)) h17
      have h129 : RA E G A := «lemma:ray5» E A G h126
      have h130 : EA E F D A E F := «lemma:equalanglessymmetric» A E F E F D h3
      have h131 : EA E F D G E F := «lemma:equalangleshelper» E F D A E F G F h130 h126 h128
      have h132 : BE B E A := «axiom:betweennesssymmetry» A E B h1
      have h133 : (BE E A G) ∨ (G = A) ∨ (BE E G A) := «lemma:ray1» E G A h129
      have h145 : BE B E G := by
        rcases h133 with h135 | h139 | h142
        · have h136 : BE B E A := h132
          have h137 : BE B E G := «lemma:3.7b» B E A G h136 h135
          exact h137
        · have h140 : BE B E G := by subst h139; exact h132
          exact h140
        · have h143 : BE B E G := «axiom:innertransitivity» B E A G h132 h142
          exact h143
      have h146 : BE G E B := «axiom:betweennesssymmetry» B E G h145
      have h147 : E = E := «cn:equalityreflexive» E
      have h148 : CO E F E := Or.inr (Or.inl h147)
      have h162 : NC E F G := by
        have hf : (CO E F G) → False := by
          intro h149
          have h150 : CO A B G := h20.2.2.1
          have h151 : CO B A G := («lemma:collinearorder» A B G h150).1
          have h152 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          have h153 : CO B A E := («lemma:collinearorder» A E B h152).2.2.1
          have h154 : CO A G E := «lemma:collinear4» B A G E h151 h153 h25
          have h155 : CO G E A := («lemma:collinearorder» A G E h154).2.1
          have h156 : CO G E F := («lemma:collinearorder» E F G h149).2.2.1
          have h157 : NE E G := («lemma:betweennotequal» B E G h145).1
          have h158 : NE G E := «lemma:inequalitysymmetric» E G h157
          have h159 : CO E A F := «lemma:collinear4» G E A F h155 h156 h158
          have h160 : CO E F A := («lemma:collinearorder» E A F h159).2.2.2.1
          have h161 : NC E F A := h7.2.2
          exact nc_co_false h161 h160
        exact nc_of_not_co hf
      have h163 : NC E F A := h7.2.2
      have h164 : SS A G E F := ⟨B, E, E, h148, h148, h1, h146, h163, h162⟩
      have h165 : SS G A E F := («lemma:samesidesymmetric» A G E F h164).1
      have h166 : OS A E F D := h4
      have h167 : OS G E F D := «lemma:planeseparation» G A E F D h165 h166
      obtain ⟨P, h168⟩ := id h167
      have h169 : BE G P D := h168.1
      have h170 : CO G P D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h169))))
      have h171 : CO E F P := h168.2.1
      have h187 : P = F := by
        have hf : (NE P F) → False := by
          intro h172
          have h173 : NE G D := («lemma:betweennotequal» G P D h169).2.2
          have h174 : CO G D P := («lemma:collinearorder» G P D h170).2.2.2.1
          have h175 : CO C D G := h20.2.2.2
          have h176 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          have h177 : CO C D F := («lemma:collinearorder» C F D h176).2.2.2.1
          have h178 : CO D G F := «lemma:collinear4» C D G F h175 h177 h6
          have h179 : CO G D F := («lemma:collinearorder» D G F h178).1
          have h180 : CO D P F := «lemma:collinear4» G D P F h174 h179 h173
          have h181 : CO P F D := («lemma:collinearorder» D P F h180).2.1
          have h182 : CO P F E := («lemma:collinearorder» E F P h171).2.2.2.2
          have h183 : CO F D E := «lemma:collinear4» P F D E h181 h182 h172
          have h186 : NC F D E := by
            have hf : (CO F D E) → False := by
              intro h184
              have h185 : CO E F D := («lemma:collinearorder» F D E h184).2.2.1
              exact nc_co_false h16 h185
            exact nc_of_not_co hf
          exact nc_co_false h186 h183
        exact Classical.byContradiction hf
      have h188 : BE G F D := by subst h187; exact h169
      have h189 : RA E A G := h126
      have h192 : NC F E A := by
        have hf : (CO F E A) → False := by
          intro h190
          have h191 : CO E F A := («lemma:collinearorder» F E A h190).1
          exact nc_co_false h10 h191
        exact nc_of_not_co hf
      have h193 : EA F E A F E A := «lemma:equalanglesreflexive» F E A h192
      have h194 : EA F E A F E G := «lemma:equalangleshelper» F E A F E A F G h193 h128 h189
      have h195 : EA F E G F E A := «lemma:equalanglessymmetric» F E A F E G h194
      obtain ⟨v9_U, v10_V, v11_u, v12_v, h196'⟩ := id h195
      have h196 : NC F E G := h196'.2.2.2.2.2.2.2
      have h197 : BE G F D := h188
      have h200 : NC E G F := by
        have hf : (CO E G F) → False := by
          intro h198
          have h199 : CO F E G := («lemma:collinearorder» E G F h198).2.2.1
          exact nc_co_false h196 h199
        exact nc_of_not_co hf
      have h201 : TR E G F := h200
      have h202 : AO G E F E F D := («proposition:16» E G F D h201 h197).1
      have h203 : AO E F D E F D := «lemma:angleorderrespectscongruence2» G E F E F D E F D h202 h131
      have h204 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h203
      exact h204 h203
    have h206 : (A = E) ∨ (A = G) ∨ (E = G) ∨ (BE E A G) ∨ (BE A E G) ∨ (BE A G E) := h27
    have h323 : ¬(ME A B C D) := by
      rcases h206 with h208 | h213 | h244 | h303 | h310 | h315
      · have h211 : ¬(ME A B C D) := by
          intro h209
          have h210 : NE A E := h12
          exact h210 h208
        exact h211
      · have h231 : H = F := by
          have hf : (NE H F) → False := by
            intro h214
            have h215 : CO C D G := h20.2.2.2
            have h216 : CO C D F := («lemma:collinearorder» C F D h13).2.2.2.1
            have h217 : NE C D := h6
            have h218 : CO D G F := «lemma:collinear4» C D G F h215 h216 h217
            have h219 : CO D A F := by subst h213; exact h218
            have h220 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
            have h221 : CO D A H := («lemma:collinearorder» A H D h220).2.2.1
            have h222 : NE A D := («lemma:betweennotequal» A H D h8).2.2
            have h223 : NE D A := «lemma:inequalitysymmetric» A D h222
            have h224 : CO A F H := «lemma:collinear4» D A F H h219 h221 h223
            have h225 : CO H F A := («lemma:collinearorder» A F H h224).2.2.2.2
            have h226 : CO E F H := h7.2.1
            have h227 : CO H F E := («lemma:collinearorder» E F H h226).2.2.2.2
            have h228 : CO F A E := «lemma:collinear4» H F A E h225 h227 h214
            have h229 : CO E F A := («lemma:collinearorder» F A E h228).2.2.1
            have h230 : NC E F A := h7.2.2
            exact nc_co_false h230 h229
          exact Classical.byContradiction hf
        have h232 : BE A F D := by subst h231; exact h8
        have h235 : NC E A F := by
          have hf : (CO E A F) → False := by
            intro h233
            have h234 : CO E F A := («lemma:collinearorder» E A F h233).2.2.2.1
            exact nc_co_false h10 h234
          exact nc_of_not_co hf
        have h236 : TR E A F := h235
        have h237 : AO A E F E F D := («proposition:16» E A F D h236 h232).1
        have h238 : EA E F D A E F := «lemma:equalanglessymmetric» A E F E F D h3
        have h239 : AO E F D E F D := «lemma:angleorderrespectscongruence2» A E F E F D E F D h237 h238
        have h242 : ¬(ME A B C D) := by
          intro h240
          have h241 : ¬(AO E F D E F D) := «lemma:angletrichotomy» E F D E F D h239
          exact h241 h239
        exact h242
      · have h245 : CO C D E := by subst h244; exact h22
        have h246 : CO C D F := («lemma:collinearorder» C F D h13).2.2.2.1
        have h247 : CO D E F := «lemma:collinear4» C D E F h245 h246 h6
        have h248 : CO E F D := («lemma:collinearorder» D E F h247).2.1
        have h249 : CO E F H := h7.2.1
        have h297 : E = F := by
          have hf : (NE E F) → False := by
            intro h250
            have h251 : CO F D H := «lemma:collinear4» E F D H h248 h249 h250
            have h252 : CO D H F := («lemma:collinearorder» F D H h251).2.1
            have h253 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
            have h254 : CO D H A := («lemma:collinearorder» A H D h253).2.2.2.2
            have h255 : NE H D := («lemma:betweennotequal» A H D h8).1
            have h256 : NE D H := «lemma:inequalitysymmetric» H D h255
            have h257 : CO H F A := «lemma:collinear4» D H F A h252 h254 h256
            have h258 : CO E F H := h7.2.1
            have h259 : CO H F E := («lemma:collinearorder» E F H h258).2.2.2.2
            have h264 : H = F := by
              have hf : (NE H F) → False := by
                intro h260
                have h261 : CO F A E := «lemma:collinear4» H F A E h257 h259 h260
                have h262 : CO E F A := («lemma:collinearorder» F A E h261).2.2.1
                have h263 : NC E F A := h7.2.2
                exact nc_co_false h263 h262
              exact Classical.byContradiction hf
            have h265 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
            have h266 : CO A F D := by subst h264; exact h253
            have h267 : CO D F A := («lemma:collinearorder» A F D h266).2.2.2.2
            have h268 : CO D F C := («lemma:collinearorder» C D F h246).2.1
            have h269 : NE H D := («lemma:betweennotequal» A H D h8).1
            have h270 : NE D H := «lemma:inequalitysymmetric» H D h269
            have h271 : NE D F := by subst h264; exact h256
            have h272 : CO F A C := «lemma:collinear4» D F A C h267 h268 h271
            have h273 : CO C F A := («lemma:collinearorder» F A C h272).2.2.1
            have h274 : CO C D G := h20.2.2.2
            have h275 : CO D C G := («lemma:collinearorder» C D G h274).1
            have h276 : CO C D F := («lemma:collinearorder» D F C h268).2.2.1
            have h277 : CO D C F := («lemma:collinearorder» C D F h276).1
            have h278 : NE D C := «lemma:inequalitysymmetric» C D h6
            have h279 : CO C G F := «lemma:collinear4» D C G F h275 h277 h278
            have h280 : CO C F G := («lemma:collinearorder» C G F h279).2.2.2.1
            have h285 : C = F := by
              have hf : (NE C F) → False := by
                intro h281
                have h282 : CO F A G := «lemma:collinear4» C F A G h273 h280 h281
                have h283 : CO F A E := by subst h244; exact h282
                have h284 : CO E F A := («lemma:collinearorder» F A E h283).2.2.1
                exact nc_co_false h10 h284
              exact Classical.byContradiction hf
            have h286 : CO A H D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
            have h287 : CO A C D := by subst h285; exact h266
            have h288 : CO C D A := («lemma:collinearorder» A C D h287).2.1
            have h289 : CO F D A := by subst h285; exact h288
            have h290 : CO C D E := h245
            have h291 : CO F D E := by subst h285; exact h245
            have h292 : CO D F E := («lemma:collinearorder» F D E h291).1
            have h293 : CO D F A := («lemma:collinearorder» F D A h289).1
            have h294 : NE D F := h271
            have h295 : CO F E A := «lemma:collinear4» D F E A h292 h293 h294
            have h296 : CO E F A := («lemma:collinearorder» F E A h295).1
            exact nc_co_false h10 h296
          exact Classical.byContradiction hf
        have h298 : CO E F A := Or.inl h297
        have h301 : ¬(ME A B C D) := by
          intro h299
          have h300 : NC E F A := h7.2.2
          exact nc_co_false h300 h298
        exact h301
      · have h304 : NE E A := («lemma:betweennotequal» E A G h303).2.1
        have h305 : RA E A G := «lemma:ray4» E G A (Or.inr (Or.inr (h303))) h304
        have h308 : ¬(ME A B C D) := by
          intro h306
          have h307 : ¬(RA E A G) := h205
          exact h307 h305
        exact h308
      · have h313 : ¬(ME A B C D) := by
          intro h311
          have h312 : ¬(BE A E G) := h125
          exact h312 h310
        exact h313
      · have h316 : BE E G A := «axiom:betweennesssymmetry» A G E h315
        have h317 : NE E A := («lemma:betweennotequal» E G A h316).2.2
        have h318 : RA E A G := «lemma:ray4» E G A (Or.inl h316) h317
        have h321 : ¬(ME A B C D) := by
          intro h319
          have h320 : ¬(RA E A G) := h205
          exact h320 h318
        exact h321
    exact h323 h19
  have h326 : A = A := «cn:equalityreflexive» A
  have h327 : CO A B A := Or.inr (Or.inl h326)
  have h328 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1)))))
  have h329 : D = D := «cn:equalityreflexive» D
  have h330 : CO C D D := Or.inr (Or.inr (Or.inl h329))
  have h331 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h332 : NE A E := («lemma:betweennotequal» A E B h1).2.1
  have h333 : NE F D := («lemma:betweennotequal» C F D h2).1
  have h334 : BE A H D := h7.1
  have h335 : BE E H F := «lemma:collinearbetween» A E B C F D H h11 h13 h5 h6 h332 h333 h324 h334 h9
  have h336 : BE F H E := «axiom:betweennesssymmetry» E H F h335
  have h337 : (NE A B) ∧ (NE C D) ∧ (CO A B A) ∧ (CO A B E) ∧ (NE A E) ∧ (CO C D F) ∧ (CO C D D) ∧ (NE F D) ∧ (¬(ME A B C D)) ∧ (BE A H D) ∧ (BE F H E) := ⟨h5, h6, h327, h328, h12, h331, h330, h14, h324, h8, h336⟩
  have h338 : PR A B C D := ⟨A, E, F, D, H, h5, h6, h327, h328, h332, h331, h330, h333, h324, h334, h336⟩
  exact h338

end Euclid
