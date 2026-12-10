import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_III_18
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_insideoutside
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_planeseparation
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_twosides
import EuclidLean.Prop12

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.2A» (J G P Q E F B c : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : SS c G E F) :
    ∃ X, (ON X J) ∧ (RA B c X) := by
  obtain ⟨k, s, t, x, h4⟩ := id h2
  have h5 : ON B J := h4.2.1
  have h6 : BE E B x := h4.2.2.1
  have h7 : ¬(LC E x J) := h4.2.2.2.1
  have h8 : CO E F x := h4.2.2.2.2.1
  have h9 : NE E F := h4.2.2.2.2.2
  obtain ⟨d, a, b, h10⟩ := id h3
  have h11 : NC E F c := h10.2.2.2.2.1
  have h12 : NC E F G := h10.2.2.2.2.2
  have h13 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h5
  have h14 : NE B G := «lemma:inequalitysymmetric» G B h13
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h5
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h13 h15
  have h17 : G = G := «cn:equalityreflexive» G
  have h18 : (G = G) ∨ (LT G G P Q) := Or.inl h17
  have h19 : IC G J := ⟨G, P, Q, h1, Or.inl h17⟩
  have h20 : E = E := «cn:equalityreflexive» E
  have h21 : CO E F E := Or.inr (Or.inl h20)
  have h22 : F = F := «cn:equalityreflexive» F
  have h23 : CO E F F := Or.inr (Or.inr (Or.inl h22))
  have h24 : NE E B := («lemma:betweennotequal» E B x h6).2.1
  have h25 : NE B E := «lemma:inequalitysymmetric» E B h24
  have h26 : CO E B x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h27 : NE E x := («lemma:betweennotequal» E B x h6).2.2
  have h28 : CO E x B := («lemma:collinearorder» E B x h26).2.2.2.1
  have h29 : CO E x F := («lemma:collinearorder» E F x h8).2.2.2.1
  have h30 : CO E x E := Or.inr (Or.inl h20)
  have h31 : CO E F B := «lemma:collinear5» E x E F B h27 h30 h29 h28
  have h32 : CO E B F := («lemma:collinearorder» E F B h31).2.2.2.1
  have h33 : NC E B c := «lemma:NChelper» E F c E B h11 h21 h31 h24
  have h34 : NE B c := («lemma:NCdistinct» E B c h33).2.1
  have h35 : SS G c E F := («lemma:samesidesymmetric» c G E F h3).1
  obtain ⟨X, h241⟩ : ∃ X, (ON X J) ∧ (RA B c X) := by
    have hor : (CO B c G) ∨ (¬(CO B c G)) := Classical.byCases (fun h : CO B c G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h37 | h84
    · obtain ⟨i, X, h38⟩ := «postulate:line-circle» J G P Q G B h1 h19 h14
      have h39 : BE B G X := h38.2.1
      have h40 : ON X J := h38.2.2.2.1
      have h41 : (B = c) ∨ (B = G) ∨ (c = G) ∨ (BE c B G) ∨ (BE B c G) ∨ (BE B G c) := h37
      have h77 : RA B c G := by
        rcases h41 with h43 | h48 | h53 | h58 | h69 | h73
        · have h46 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h44
              have h45 : NE B c := h34
              exact h45 h43
            exact Classical.byContradiction hf
          exact h46
        · have h51 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h49
              have h50 : NE B G := h14
              exact h50 h48
            exact Classical.byContradiction hf
          exact h51
        · have h54 : G = c := «lemma:equalitysymmetric» c G h53
          have h55 : (BE B G c) ∨ (G = c) ∨ (BE B c G) := Or.inr (Or.inl h54)
          have h56 : RA B c G := «lemma:ray4» B G c (Or.inr (Or.inl h54)) h34
          exact h56
        · have h67 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h59
              have h60 : OS c E F G := ⟨B, h58, h31, h11⟩
              have h61 : SS G c E F := («lemma:samesidesymmetric» c G E F h3).1
              have h62 : OS G E F G := «lemma:planeseparation» G c E F G h61 h60
              obtain ⟨e, h63⟩ := id h62
              have h64 : BE G e G := h63.1
              have h65 : NE G G := («lemma:betweennotequal» G e G h64).2.2
              have h66 : G = G := «cn:equalityreflexive» G
              exact h65 h66
            exact Classical.byContradiction hf
          exact h67
        · have h70 : (BE B G c) ∨ (G = c) ∨ (BE B c G) := Or.inr (Or.inr (h69))
          have h71 : RA B c G := «lemma:ray4» B G c (Or.inr (Or.inr (h69))) h34
          exact h71
        · have h74 : (BE B G c) ∨ (G = c) ∨ (BE B c G) := Or.inl h73
          have h75 : RA B c G := «lemma:ray4» B G c (Or.inl h73) h34
          exact h75
      have h78 : (BE B X G) ∨ (X = G) ∨ (BE B G X) := Or.inr (Or.inr (h39))
      have h79 : RA B G X := «lemma:ray4» B X G (Or.inr (Or.inr (h39))) h14
      have h80 : RA B G c := «lemma:ray5» B c G h77
      have h81 : RA B c X := «lemma:ray3» B G c X h80 h79
      have h82 : (ON X J) ∧ (RA B c X) := ⟨h40, h81⟩
      exact ⟨X, h82⟩
    · have h87 : NC B c G := by
        have hf : (CO B c G) → False := by
          intro h85
          have h86 : ¬(CO B c G) := h84
          exact h86 h85
        exact nc_of_not_co hf
      obtain ⟨M, h88⟩ := «proposition:12» B c G h34 h87
      obtain ⟨u, h89⟩ := id h88
      have h90 : CO B c M := h89.2.1
      have h91 : CO B c u := h89.2.2.1
      have h92 : RR u M G := h89.2.2.2
      have h93 : NC u M G := «lemma:rightangleNC» u M G h92
      have h94 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
      obtain ⟨y, h95⟩ := id h94
      have h96 : CO E F y := h95.2.2.1
      have h97 : RR y B G := h95.2.2.2
      have h98 : NC y B G := «lemma:rightangleNC» y B G h97
      have h99 : NE y B := («lemma:NCdistinct» y B G h98).1
      have h100 : CO y B E := «lemma:collinear5» E F y B E h9 h96 h31 h21
      have h101 : CO y B F := «lemma:collinear5» E F y B F h9 h96 h31 h23
      have h102 : RR E B G := «lemma:collinearright» y B G E h97 h100 h24
      have h103 : RR G B E := «lemma:8.2» E B G h102
      have h121 : NE M B := by
        intro h104
        have h105 : RR u B G := by subst h104; exact h92
        have h106 : RR G B u := «lemma:8.2» u B G h105
        have h107 : CO B E u := «lemma:erectedperpendicularunique3» G B E u h103 h106
        have h108 : NC u B G := «lemma:rightangleNC» u B G h105
        have h109 : NE u B := («lemma:NCdistinct» u B G h108).1
        have h110 : NE B u := «lemma:inequalitysymmetric» u B h109
        have h111 : CO B u c := («lemma:collinearorder» B c u h91).2.2.2.1
        have h112 : CO B u E := («lemma:collinearorder» B E u h107).2.2.2.1
        have h113 : B = B := «cn:equalityreflexive» B
        have h114 : CO B u B := Or.inr (Or.inl h113)
        have h115 : CO c E B := «lemma:collinear5» B u c E B h110 h111 h112 h114
        have h116 : CO E B c := («lemma:collinearorder» c E B h115).2.1
        have h117 : CO E B E := Or.inr (Or.inl h20)
        have h118 : CO c F E := «lemma:collinear5» E B c F E h24 h116 h32 h117
        have h119 : CO E F c := («lemma:collinearorder» c F E h118).2.2.2.2
        have h120 : NC E F c := h10.2.2.2.2.1
        exact nc_co_false h120 h119
      have h122 : NE B M := «lemma:inequalitysymmetric» M B h121
      have h123 : B = B := «cn:equalityreflexive» B
      have h124 : CO B c B := Or.inr (Or.inl h123)
      have h125 : CO u M B := «lemma:collinear5» B c u M B h34 h91 h90 h124
      have h126 : RR B M G := «lemma:collinearright» u M G B h92 h125 h122
      have h127 : LT M G B G := («lemma:legsmallerhypotenuse» B M G h126).2
      have h128 : EE B G P Q := («lemma:congruenceflip» G B P Q h15).2.1
      have h129 : LT M G P Q := «lemma:lessthancongruence» M G B G P Q h127 h128
      have h130 : EE M G G M := «cn:equalityreverse» M G
      have h131 : LT G M P Q := «lemma:lessthancongruence2» M G P Q G M h129 h130
      have h132 : (M = G) ∨ (LT G M P Q) := Or.inr (h131)
      have h133 : IC M J := ⟨G, P, Q, h1, Or.inr (h131)⟩
      have h134 : ¬(ON M J) := «lemma:insidenoton» J G P Q M h1 h133 h16
      have h192 : SS M G E F := by
        have hor : (CO E F M) ∨ (¬(CO E F M)) := Classical.byCases (fun h : CO E F M => Or.inl h) (fun h => Or.inr h)
        rcases hor with h136 | h151
        · have h149 : SS M G E F := by
            have hf : (¬(SS M G E F)) → False := by
              intro h137
              obtain ⟨Y, h138⟩ := «lemma:extension» M B M B h121 h121
              have h139 : BE M B Y := h138.1
              have h140 : OC Y J := «lemma:insideoutside» J G P Q M B Y h1 h16 h133 h5 h139
              have h141 : CA M Y J B := ⟨G, P, Q, h1, h5, h139, h133, h140⟩
              have h142 : CO E x M := «lemma:collinear5» E F E x M h9 h21 h8 h136
              have h143 : CO M B E := «lemma:collinear5» E x M B E h27 h142 h28 h30
              have h144 : CO M B x := «lemma:collinear5» E F M B x h9 h136 h31 h8
              have h145 : CO M B Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h139))))
              have h146 : CO E x Y := «lemma:collinear5» M B E x Y h121 h143 h144 h145
              have h147 : LC E x J := ⟨G, P, Q, M, Y, B, h1, h142, h146, h28, h141⟩
              have h148 : ¬(LC E x J) := h4.2.2.2.1
              exact h148 h147
            exact Classical.byContradiction hf
          exact h149
        · have h154 : NC E F M := by
            have hf : (CO E F M) → False := by
              intro h152
              have h153 : ¬(CO E F M) := h151
              exact h153 h152
            exact nc_of_not_co hf
          have h155 : NE M G := («lemma:NCdistinct» u M G h93).2.1
          have h156 : (SS M G E F) ∨ (OS M E F G) := «lemma:twosides» E F M G h9 h155 h154 h12
          have h190 : SS M G E F := by
            rcases h156 with h158 | h160
            · exact h158
            · have h188 : SS M G E F := by
                have hf : (¬(SS M G E F)) → False := by
                  intro h161
                  obtain ⟨z, h162⟩ := id h160
                  have h163 : BE M z G := h162.1
                  have h164 : CO E F z := h162.2.1
                  have h165 : BE G z M := «axiom:betweennesssymmetry» M z G h163
                  have h166 : EE G z G z := «cn:congruencereflexive» G z
                  have h167 : LT G z G M := ⟨z, h165, h166⟩
                  have h168 : LT G z P Q := «lemma:lessthantransitive» G z G M P Q h167 h131
                  have h169 : (z = G) ∨ (LT G z P Q) := Or.inr (h168)
                  have h170 : IC z J := ⟨G, P, Q, h1, Or.inr (h168)⟩
                  have h171 : ¬(ON z J) := «lemma:insidenoton» J G P Q z h1 h170 h16
                  have h176 : NE z B := by
                    intro h172
                    have h173 : B = z := «lemma:equalitysymmetric» z B h172
                    have h174 : ON z J := by subst h172; exact h5
                    have h175 : ¬(ON z J) := h171
                    exact h175 h174
                  obtain ⟨V, h177⟩ := «lemma:extension» z B z B h176 h176
                  have h178 : BE z B V := h177.1
                  have h179 : OC V J := «lemma:insideoutside» J G P Q z B V h1 h16 h170 h5 h178
                  have h180 : CA z V J B := ⟨G, P, Q, h1, h5, h178, h170, h179⟩
                  have h181 : CO E x z := «lemma:collinear5» E F E x z h9 h21 h8 h164
                  have h182 : CO z B E := «lemma:collinear5» E x z B E h27 h181 h28 h30
                  have h183 : CO z B x := «lemma:collinear5» E F z B x h9 h164 h31 h8
                  have h184 : CO z B V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h178))))
                  have h185 : CO E x V := «lemma:collinear5» z B E x V h176 h182 h183 h184
                  have h186 : LC E x J := ⟨G, P, Q, z, V, B, h1, h181, h185, h28, h180⟩
                  have h187 : ¬(LC E x J) := h4.2.2.2.1
                  exact h187 h186
                exact Classical.byContradiction hf
              exact h188
          exact h190
      have h193 : SS M c E F := «lemma:samesidetransitive» M G E F c h192 h35
      have h194 : SS c M E F := («lemma:samesidesymmetric» M c E F h193).1
      have h195 : (B = c) ∨ (B = M) ∨ (c = M) ∨ (BE c B M) ∨ (BE B c M) ∨ (BE B M c) := h90
      have h231 : RA B c M := by
        rcases h195 with h197 | h202 | h207 | h212 | h223 | h227
        · have h200 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h198
              have h199 : NE B c := h34
              exact h199 h197
            exact Classical.byContradiction hf
          exact h200
        · have h205 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h203
              have h204 : NE B M := h122
              exact h204 h202
            exact Classical.byContradiction hf
          exact h205
        · have h208 : M = c := «lemma:equalitysymmetric» c M h207
          have h209 : (BE B M c) ∨ (M = c) ∨ (BE B c M) := Or.inr (Or.inl h208)
          have h210 : RA B c M := «lemma:ray4» B M c (Or.inr (Or.inl h208)) h34
          exact h210
        · have h221 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h213
              have h214 : OS c E F M := ⟨B, h212, h31, h11⟩
              have h215 : SS M c E F := («lemma:samesidesymmetric» c M E F h194).1
              have h216 : OS M E F M := «lemma:planeseparation» M c E F M h215 h214
              obtain ⟨e, h217⟩ := id h216
              have h218 : BE M e M := h217.1
              have h219 : NE M M := («lemma:betweennotequal» M e M h218).2.2
              have h220 : M = M := «cn:equalityreflexive» M
              exact h219 h220
            exact Classical.byContradiction hf
          exact h221
        · have h224 : (BE B M c) ∨ (M = c) ∨ (BE B c M) := Or.inr (Or.inr (h223))
          have h225 : RA B c M := «lemma:ray4» B M c (Or.inr (Or.inr (h223))) h34
          exact h225
        · have h228 : (BE B M c) ∨ (M = c) ∨ (BE B c M) := Or.inl h227
          have h229 : RA B c M := «lemma:ray4» B M c (Or.inl h227) h34
          exact h229
      obtain ⟨i, X, h232⟩ := «postulate:line-circle» J G P Q M B h1 h133 h122
      have h233 : BE B M X := h232.2.1
      have h234 : ON X J := h232.2.2.2.1
      have h235 : (BE B X M) ∨ (X = M) ∨ (BE B M X) := Or.inr (Or.inr (h233))
      have h236 : RA B M X := «lemma:ray4» B X M (Or.inr (Or.inr (h233))) h122
      have h237 : RA B M c := «lemma:ray5» B c M h231
      have h238 : RA B c X := «lemma:ray3» B M c X h237 h236
      have h239 : (ON X J) ∧ (RA B c X) := ⟨h234, h238⟩
      exact ⟨X, h239⟩
  exact ⟨X, h241⟩

end Euclid
