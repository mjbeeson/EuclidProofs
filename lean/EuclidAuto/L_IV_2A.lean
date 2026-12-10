import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_III_18
import EuclidAuto.L_NChelper
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_extension
import EuclidAuto.L_insidenoton
import EuclidAuto.L_insideoutside
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_twosides
import EuclidAuto.Prop12
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.2A» (J G P Q E F B c : 𝕄) (h1 : CI J G P Q) (h2 : TA E F J B) (h3 : SS c G E F) :
    ∃ X, (ON X J) ∧ (RA B c X) := by
  obtain ⟨k, s, t, x, h4⟩ := id h2
  obtain ⟨d, a, b, h10⟩ := id h3
  have h13 : NE G B := «lemma:centernotoncircle» J G P Q B h1 (by bk)
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 (by bk)
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h13 h15
  have h19 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
  have h21 : CO E F E := Or.inr (Or.inl (show E = E by bk))
  have h23 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h26 : CO E B x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E B x by bk)))))
  have h30 : CO E x E := Or.inr (Or.inl (show E = E by bk))
  have h31 : CO E F B := «lemma:collinear5» E x E F B (by bk) h30 (by bk) (by bk)
  have h33 : NC E B c := «lemma:NChelper» E F c E B (by bk) h21 h31 (by bk)
  obtain ⟨X, h241⟩ : ∃ X, (ON X J) ∧ (RA B c X) := by
    have hor : (CO B c G) ∨ (¬(CO B c G)) := Classical.byCases (fun h : CO B c G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h37 | h84
    · obtain ⟨i, X, h38⟩ := «postulate:line-circle» J G P Q G B h1 h19 (by bk)
      have h41 : (B = c) ∨ (B = G) ∨ (c = G) ∨ (BE c B G) ∨ (BE B c G) ∨ (BE B G c) := h37
      have h77 : RA B c G := by
        rcases h41 with h43 | h48 | h53 | h58 | h69 | h73
        · have h46 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h44
              exact (show NE B c by bk) h43
            exact Classical.byContradiction hf
          exact h46
        · have h51 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h49
              exact (show NE B G by bk) h48
            exact Classical.byContradiction hf
          exact h51
        · have h56 : RA B c G := «lemma:ray4» B G c (Or.inr (Or.inl (show G = c by bk))) (by bk)
          exact h56
        · have h67 : RA B c G := by
            have hf : (¬(RA B c G)) → False := by
              intro h59
              have h60 : OS c E F G := ⟨B, h58, h31, (show NC E F c by bk)⟩
              have h62 : OS G E F G := «lemma:planeseparation» G c E F G (by bk) h60
              obtain ⟨e, h63⟩ := id h62
              exact (show NE G G by bk) (show G = G by bk)
            exact Classical.byContradiction hf
          exact h67
        · have h71 : RA B c G := «lemma:ray4» B G c (Or.inr (Or.inr (h69))) (by bk)
          exact h71
        · have h75 : RA B c G := «lemma:ray4» B G c (Or.inl h73) (by bk)
          exact h75
      have h79 : RA B G X := «lemma:ray4» B X G (Or.inr (Or.inr ((show BE B G X by bk)))) (by bk)
      have h80 : RA B G c := «lemma:ray5» B c G h77
      have h81 : RA B c X := «lemma:ray3» B G c X h80 h79
      exact ⟨X, (show (ON X J) ∧ (RA B c X) by bk)⟩
    · have h87 : NC B c G := by
        have hf : (CO B c G) → False := by
          intro h85
          exact (show ¬(CO B c G) by bk) h85
        exact nc_of_not_co hf
      obtain ⟨M, h88⟩ := «proposition:12» B c G (by bk) h87
      obtain ⟨u, h89⟩ := id h88
      have h93 : NC u M G := «lemma:rightangleNC» u M G (by bk)
      have h94 : PA G B E F B := «lemma:III.18» J G P Q E F B h1 h2
      obtain ⟨y, h95⟩ := id h94
      have h98 : NC y B G := «lemma:rightangleNC» y B G (by bk)
      have h100 : CO y B E := «lemma:collinear5» E F y B E (by bk) (by bk) h31 h21
      have h101 : CO y B F := «lemma:collinear5» E F y B F (by bk) (by bk) h31 h23
      have h102 : RR E B G := «lemma:collinearright» y B G E (by bk) h100 (by bk)
      have h103 : RR G B E := «lemma:8.2» E B G h102
      have h121 : NE M B := by
        intro h104
        have h105 : RR u B G := by have hr := (show RR u M G by bk); subst h104; exact hr
        have h106 : RR G B u := «lemma:8.2» u B G h105
        have h107 : CO B E u := «lemma:erectedperpendicularunique3» G B E u h103 h106
        have h108 : NC u B G := «lemma:rightangleNC» u B G h105
        have h114 : CO B u B := Or.inr (Or.inl (show B = B by bk))
        have h115 : CO c E B := «lemma:collinear5» B u c E B (by bk) (by bk) (by bk) h114
        have h117 : CO E B E := Or.inr (Or.inl (show E = E by bk))
        have h118 : CO c F E := «lemma:collinear5» E B c F E (by bk) (by bk) (by bk) h117
        exact nc_co_false (show NC E F c by bk) (show CO E F c by bk)
      have h124 : CO B c B := Or.inr (Or.inl (show B = B by bk))
      have h125 : CO u M B := «lemma:collinear5» B c u M B (by bk) (by bk) (by bk) h124
      have h126 : RR B M G := «lemma:collinearright» u M G B (by bk) h125 (by bk)
      have h127 : LT M G B G := («lemma:legsmallerhypotenuse» B M G h126).2
      have h129 : LT M G P Q := «lemma:lessthancongruence» M G B G P Q h127 (by bk)
      have h130 : EE M G G M := «cn:equalityreverse» M G
      have h131 : LT G M P Q := «lemma:lessthancongruence2» M G P Q G M h129 h130
      have h133 : IC M J := ⟨G, P, Q, h1, Or.inr (h131)⟩
      have h134 : ¬(ON M J) := «lemma:insidenoton» J G P Q M h1 h133 h16
      have h192 : SS M G E F := by
        have hor : (CO E F M) ∨ (¬(CO E F M)) := Classical.byCases (fun h : CO E F M => Or.inl h) (fun h => Or.inr h)
        rcases hor with h136 | h151
        · have h149 : SS M G E F := by
            have hf : (¬(SS M G E F)) → False := by
              intro h137
              obtain ⟨Y, h138⟩ := «lemma:extension» M B M B h121 h121
              have h140 : OC Y J := «lemma:insideoutside» J G P Q M B Y h1 h16 h133 (by bk) (by bk)
              have h141 : CA M Y J B := ⟨G, P, Q, h1, (show ON B J by bk), (show BE M B Y by bk), h133, h140⟩
              have h142 : CO E x M := «lemma:collinear5» E F E x M (by bk) h21 (by bk) h136
              have h143 : CO M B E := «lemma:collinear5» E x M B E (by bk) h142 (by bk) h30
              have h144 : CO M B x := «lemma:collinear5» E F M B x (by bk) h136 h31 (by bk)
              have h145 : CO M B Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M B Y by bk)))))
              have h146 : CO E x Y := «lemma:collinear5» M B E x Y h121 h143 h144 h145
              have h147 : LC E x J := ⟨G, P, Q, M, Y, B, h1, h142, h146, (show CO E x B by bk), h141⟩
              exact (show ¬(LC E x J) by bk) h147
            exact Classical.byContradiction hf
          exact h149
        · have h154 : NC E F M := by
            have hf : (CO E F M) → False := by
              intro h152
              exact (show ¬(CO E F M) by bk) h152
            exact nc_of_not_co hf
          have h156 : (SS M G E F) ∨ (OS M E F G) := «lemma:twosides» E F M G (by bk) (by bk) h154 (by bk)
          have h190 : SS M G E F := by
            rcases h156 with h158 | h160
            · exact h158
            · have h188 : SS M G E F := by
                have hf : (¬(SS M G E F)) → False := by
                  intro h161
                  obtain ⟨z, h162⟩ := id h160
                  have h167 : LT G z G M := ⟨z, (show BE G z M by bk), (show EE G z G z by bk)⟩
                  have h168 : LT G z P Q := «lemma:lessthantransitive» G z G M P Q h167 h131
                  have h170 : IC z J := ⟨G, P, Q, h1, Or.inr (h168)⟩
                  have h171 : ¬(ON z J) := «lemma:insidenoton» J G P Q z h1 h170 h16
                  have h176 : NE z B := by
                    intro h172
                    have h174 : ON z J := by have hr := (show ON B J by bk); subst h172; exact hr
                    exact (show ¬(ON z J) by bk) h174
                  obtain ⟨V, h177⟩ := «lemma:extension» z B z B h176 h176
                  have h179 : OC V J := «lemma:insideoutside» J G P Q z B V h1 h16 h170 (by bk) (by bk)
                  have h180 : CA z V J B := ⟨G, P, Q, h1, (show ON B J by bk), (show BE z B V by bk), h170, h179⟩
                  have h181 : CO E x z := «lemma:collinear5» E F E x z (by bk) h21 (by bk) (by bk)
                  have h182 : CO z B E := «lemma:collinear5» E x z B E (by bk) h181 (by bk) h30
                  have h183 : CO z B x := «lemma:collinear5» E F z B x (by bk) (by bk) h31 (by bk)
                  have h184 : CO z B V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE z B V by bk)))))
                  have h185 : CO E x V := «lemma:collinear5» z B E x V h176 h182 h183 h184
                  have h186 : LC E x J := ⟨G, P, Q, z, V, B, h1, h181, h185, (show CO E x B by bk), h180⟩
                  exact (show ¬(LC E x J) by bk) h186
                exact Classical.byContradiction hf
              exact h188
          exact h190
      have h193 : SS M c E F := «lemma:samesidetransitive» M G E F c h192 (by bk)
      have h195 : (B = c) ∨ (B = M) ∨ (c = M) ∨ (BE c B M) ∨ (BE B c M) ∨ (BE B M c) := (show CO B c M by bk)
      have h231 : RA B c M := by
        rcases h195 with h197 | h202 | h207 | h212 | h223 | h227
        · have h200 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h198
              exact (show NE B c by bk) h197
            exact Classical.byContradiction hf
          exact h200
        · have h205 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h203
              exact (show NE B M by bk) h202
            exact Classical.byContradiction hf
          exact h205
        · have h210 : RA B c M := «lemma:ray4» B M c (Or.inr (Or.inl (show M = c by bk))) (by bk)
          exact h210
        · have h221 : RA B c M := by
            have hf : (¬(RA B c M)) → False := by
              intro h213
              have h214 : OS c E F M := ⟨B, h212, h31, (show NC E F c by bk)⟩
              have h216 : OS M E F M := «lemma:planeseparation» M c E F M (by bk) h214
              obtain ⟨e, h217⟩ := id h216
              exact (show NE M M by bk) (show M = M by bk)
            exact Classical.byContradiction hf
          exact h221
        · have h225 : RA B c M := «lemma:ray4» B M c (Or.inr (Or.inr (h223))) (by bk)
          exact h225
        · have h229 : RA B c M := «lemma:ray4» B M c (Or.inl h227) (by bk)
          exact h229
      obtain ⟨i, X, h232⟩ := «postulate:line-circle» J G P Q M B h1 h133 (by bk)
      have h236 : RA B M X := «lemma:ray4» B X M (Or.inr (Or.inr ((show BE B M X by bk)))) (by bk)
      have h237 : RA B M c := «lemma:ray5» B c M h231
      have h238 : RA B c X := «lemma:ray3» B M c X h237 h236
      exact ⟨X, (show (ON X J) ∧ (RA B c X) by bk)⟩
  exact ⟨X, h241⟩

end Euclid
