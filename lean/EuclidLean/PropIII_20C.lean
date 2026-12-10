import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insideisosceles
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_localextension
import EuclidLean.L_outsideisosceles
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_20B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20C» (E D C B K M U V : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : EE E K E M) (h7 : BE K E M) (h8 : BE D U B) (h9 : BE D V C) (h10 : CO K M U) (h11 : CO K M V) (h12 : BE V U E) :
    DA B E C B D C := by
  have h13 : EE E C E D := «lemma:congruencesymmetric» E D E C h1
  have h14 : EE E C E B := «lemma:congruencetransitive» E C E D E B h13 h2
  have h15 : EE E B E C := «lemma:congruencesymmetric» E C E B h14
  have h16 : EE E B E D := «lemma:congruencetransitive» E B E C E D h15 h13
  have h17 : NE D E := («lemma:NCdistinct» E D C h5).2.2.2.1
  have h18 : NE E D := («lemma:NCdistinct» E D C h5).1
  obtain ⟨G, h19⟩ := «lemma:localextension» D E D h17 h18
  have h20 : BE D E G := h19.1
  have h21 : EE E G E D := h19.2
  have h22 : CO D B U := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h23 : CO D C V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h9)))))
  have h24 : D = D := «cn:equalityreflexive» D
  have h25 : CO D B D := Or.inr (Or.inl h24)
  have h26 : CO B D U := («lemma:collinearorder» D B U h22).1
  have h27 : NE D U := («lemma:betweennotequal» D U B h8).2.1
  have h28 : NE U D := «lemma:inequalitysymmetric» D U h27
  have h29 : NC U D C := «lemma:NChelper» D B C U D h3 h22 h25 h28
  have h30 : NC C D U := («lemma:NCorder» U D C h29).2.2.2.2
  have h31 : C = C := «cn:equalityreflexive» C
  have h32 : CO C D V := («lemma:collinearorder» D C V h23).1
  have h33 : D = D := «cn:equalityreflexive» D
  have h34 : CO C D D := Or.inr (Or.inr (Or.inl h33))
  have h35 : CO C D V := («lemma:collinearorder» D C V h23).1
  have h36 : NE D V := («lemma:betweennotequal» D V C h9).2.1
  have h37 : NC D V U := «lemma:NChelper» C D U D V h30 h34 h35 h36
  have h38 : NC D U V := («lemma:NCorder» D V U h37).2.2.2.1
  have h39 : NE U V := («lemma:NCdistinct» D U V h38).2.1
  have h40 : CO K E M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h41 : CO K M E := («lemma:collinearorder» K E M h40).2.2.2.1
  have h42 : CO K M U := h10
  have h43 : NE K M := («lemma:betweennotequal» K E M h7).2.2
  have h44 : CO M E U := «lemma:collinear4» K M E U h41 h42 h43
  have h45 : CO K M V := h11
  have h46 : CO M E V := «lemma:collinear4» K M E V h41 h45 h43
  have h47 : NE E M := («lemma:betweennotequal» K E M h7).1
  have h48 : NE M E := «lemma:inequalitysymmetric» E M h47
  have h49 : CO E U V := «lemma:collinear4» M E U V h44 h46 h48
  have h50 : CO U V E := («lemma:collinearorder» E U V h49).2.1
  have h53 : NE D V := («lemma:betweennotequal» D V C h9).2.1
  have h54 : RA D V C := «lemma:ray4» D C V (Or.inr (Or.inr (h9))) h53
  have h55 : NE D E := («lemma:betweennotequal» D E G h20).2.1
  have h56 : E = E := «cn:equalityreflexive» E
  have h57 : BE E U V := «axiom:betweennesssymmetry» V U E h12
  have h58 : NC D C E := («lemma:NCorder» E D C h5).2.1
  have h59 : TR D C E := h58
  obtain ⟨P, h60⟩ := «postulate:Pasch-outer» E U V D C h57 h9 h58
  have h61 : BE E P C := h60.1
  have h62 : BE D U P := h60.2
  have h63 : RA D U P := «lemma:ray4» D P U (Or.inr (Or.inr (h62))) h27
  have h64 : BE C P E := «axiom:betweennesssymmetry» E P C h61
  have h65 : NE D U := («lemma:betweennotequal» D U P h62).2.1
  have h66 : RA D U B := «lemma:ray4» D B U (Or.inr (Or.inr (h8))) h65
  have h67 : RA D B P := «lemma:ray3» D U B P h66 h63
  have h68 : NC E D C := («lemma:NCorder» D C E h58).2.2.1
  have h69 : CO E D G := Or.inr (Or.inr (Or.inr (Or.inl h20)))
  have h70 : D = D := «cn:equalityreflexive» D
  have h71 : CO E D D := Or.inr (Or.inr (Or.inl h70))
  have h72 : NE D G := («lemma:betweennotequal» D E G h20).2.2
  have h73 : NE G D := «lemma:inequalitysymmetric» D G h72
  have h74 : NC G D C := «lemma:NChelper» E D C G D h68 h69 h71 h73
  have h75 : NC D G C := («lemma:NCorder» G D C h74).1
  have h77 : RA D B P := h67
  have h78 : EE E P E P := «cn:congruencereflexive» E P
  have h79 : LT E P E C := ⟨P, h61, h78⟩
  have h80 : LT E P E B := «lemma:lessthancongruence» E P E C E B h79 h14
  have h81 : (BE D P B) ∨ (B = P) ∨ (BE D B P) := «lemma:ray1» D B P h77
  have h105 : BE B P D := by
    rcases h81 with h83 | h86 | h92
    · have h84 : BE B P D := «axiom:betweennesssymmetry» D P B h83
      exact h84
    · have h90 : BE B P D := by
        have hf : (¬(BE B P D)) → False := by
          intro h87
          have h88 : LT E P E P := by subst h86; exact h80
          have h89 : ¬(LT E P E P) := «lemma:trichotomy2» E P E P h88
          exact h89 h88
        exact Classical.byContradiction hf
      exact h90
    · have h93 : BE P B D := «axiom:betweennesssymmetry» D B P h92
      have h94 : NC E B D := («lemma:NCorder» E D B h4).2.2.2.1
      have h95 : TR E B D := h94
      have h96 : EE E B E D := h16
      have h97 : LT E D E P := «lemma:outsideisosceles» E B D P h95 h96 h93
      have h103 : BE B P D := by
        have hf : (¬(BE B P D)) → False := by
          intro h98
          have h99 : EE E D E C := h1
          have h100 : LT E C E P := «lemma:lessthancongruence2» E D E P E C h97 h99
          have h101 : ¬(LT E P E C) := «lemma:trichotomy2» E C E P h100
          have h102 : LT E P E C := ⟨P, h61, h78⟩
          exact h101 h102
        exact Classical.byContradiction hf
      exact h103
  have h106 : BE D E G := h19.1
  have h107 : NC C D G := («lemma:NCorder» D G C h75).2.2.1
  have h108 : BE C P E := h64
  obtain ⟨R, h109⟩ := «postulate:Pasch-outer» C P E D G h108 h106 h75
  have h110 : BE C R G := h109.1
  have h111 : BE D P R := h109.2
  have h112 : BE C P E := h64
  have h113 : BE E P C := «axiom:betweennesssymmetry» C P E h112
  have h114 : BE R P D := «axiom:betweennesssymmetry» D P R h111
  have h115 : BE G R C := «axiom:betweennesssymmetry» C R G h110
  have h116 : NC D G C := («lemma:NCorder» G D C h74).1
  have h117 : G = G := «cn:equalityreflexive» G
  have h118 : CO D G G := Or.inr (Or.inr (Or.inl h117))
  have h119 : CO D E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h106))))
  have h120 : CO D G E := («lemma:collinearorder» E D G h69).2.1
  have h121 : NE E G := («lemma:betweennotequal» D E G h106).1
  have h122 : NC E G C := «lemma:NChelper» D G C E G h116 h120 h118 h121
  have h123 : TR E G C := h122
  have h124 : EE E G E C := «lemma:congruencetransitive» E G E D E C h21 h1
  have h125 : LT E R E C := «lemma:insideisosceles» E G C R h123 h124 h115
  have h126 : LT E R E B := «lemma:lessthancongruence» E R E C E B h125 h14
  have h134 : ¬(BE R B D) := by
    intro h127
    have h128 : NC E B D := («lemma:NCorder» E D B h4).2.2.2.1
    have h129 : TR E B D := h128
    have h130 : LT E D E R := «lemma:outsideisosceles» E B D R h129 h16 h127
    have h131 : EE E D E B := «lemma:congruencesymmetric» E B E D h16
    have h132 : LT E B E R := «lemma:lessthancongruence2» E D E R E B h130 h131
    have h133 : ¬(LT E R E B) := «lemma:trichotomy2» E B E R h132
    exact h133 h126
  have h135 : BE D P R := h109.2
  have h136 : BE D P B := «axiom:betweennesssymmetry» B P D h105
  have h137 : NE P B := («lemma:betweennotequal» D P B h136).1
  have h138 : (BE D P R) ∧ (BE D P B) := ⟨h111, h136⟩
  have h139 : RA P B R := ⟨D, h135, h136⟩
  have h140 : (BE P R B) ∨ (B = R) ∨ (BE P B R) := «lemma:ray1» P B R h139
  have h236 : DA B E C B D C := by
    rcases h140 with h142 | h210 | h216
    · have h143 : BE B R P := «axiom:betweennesssymmetry» P R B h142
      have h144 : BE C P E := h64
      have h145 : NC E D B := h4
      have h146 : NC D B E := («lemma:NCorder» E D B h145).2.1
      have h147 : CO D P B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h136))))
      have h148 : CO D B P := («lemma:collinearorder» D P B h147).2.2.2.1
      have h149 : B = B := «cn:equalityreflexive» B
      have h150 : CO D B B := Or.inr (Or.inr (Or.inl h149))
      have h151 : NE P B := («lemma:betweennotequal» D P B h136).1
      have h152 : NC P B E := «lemma:NChelper» D B E P B h146 h148 h150 h151
      have h153 : NC E P B := («lemma:NCorder» P B E h152).2.2.1
      have h154 : E = E := «cn:equalityreflexive» E
      have h155 : CO E P E := Or.inr (Or.inl h154)
      have h156 : CO E P C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h113))))
      have h157 : NE E C := («lemma:betweennotequal» E P C h113).2.2
      have h158 : NC E C B := «lemma:NChelper» E P B E C h153 h155 h156 h157
      have h159 : NC C E B := («lemma:NCorder» E C B h158).1
      obtain ⟨Q, h160⟩ := «postulate:Pasch-outer» B R P C E h143 h144 h159
      have h161 : BE B Q E := h160.1
      have h162 : BE C R Q := h160.2
      have h163 : BE E Q B := «axiom:betweennesssymmetry» B Q E h161
      have h164 : EE E Q E Q := «cn:congruencereflexive» E Q
      have h165 : LT E Q E B := ⟨Q, h163, h164⟩
      have h166 : RA R Q G := ⟨C, h110, h162⟩
      have h167 : NE C R := («lemma:betweennotequal» C R Q h162).2.1
      have h168 : RA C R Q := «lemma:ray4» C Q R (Or.inr (Or.inr (h162))) h167
      have h169 : BE C R G := h109.1
      have h170 : RA C R G := «lemma:ray4» C G R (Or.inr (Or.inr (h169))) h167
      have h171 : RA C G Q := «lemma:ray3» C R G Q h170 h168
      have h172 : (BE C Q G) ∨ (G = Q) ∨ (BE C G Q) := «lemma:ray1» C G Q h171
      have h198 : BE C Q G := by
        rcases h172 with h174 | h176 | h185
        · exact h174
        · have h177 : LT E G E B := by subst h176; exact h165
          have h178 : EE E G E B := «lemma:congruencetransitive» E G E C E B h124 h14
          have h179 : EE E B E G := «lemma:congruencesymmetric» E G E B h178
          have h180 : LT E G E G := «lemma:lessthancongruence» E G E B E G h177 h179
          have h183 : BE C Q G := by
            have hf : (¬(BE C Q G)) → False := by
              intro h181
              have h182 : ¬(LT E G E G) := «lemma:trichotomy2» E G E G h180
              exact h182 h180
            exact Classical.byContradiction hf
          exact h183
        · have h186 : NC E G C := h122
          have h187 : TR E G C := h186
          have h188 : EE E G E C := h124
          have h189 : BE Q G C := «axiom:betweennesssymmetry» C G Q h185
          have h190 : LT E C E Q := «lemma:outsideisosceles» E G C Q h187 h188 h189
          have h191 : EE E C E B := h14
          have h192 : LT E B E Q := «lemma:lessthancongruence2» E C E Q E B h190 h191
          have h193 : LT E B E B := «lemma:lessthantransitive» E B E Q E B h192 h165
          have h196 : BE C Q G := by
            have hf : (¬(BE C Q G)) → False := by
              intro h194
              have h195 : ¬(LT E B E B) := «lemma:trichotomy2» E B E B h193
              exact h195 h193
            exact Classical.byContradiction hf
          exact h196
      have h199 : EE E D E C := h1
      have h200 : EE E D E B := h2
      have h201 : NC D B C := h3
      have h202 : NC E D B := h4
      have h203 : BE E P C := h60.1
      have h204 : BE B P D := h105
      have h205 : BE C Q G := h198
      have h206 : BE E Q B := h163
      have h207 : BE G E D := «axiom:betweennesssymmetry» D E G h106
      have h208 : DA B E C B D C := «proposition:III.20B» E D C B P Q G h199 h200 h201 h202 h68 h203 h204 h205 h206 h207
      exact h208
    · have h214 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h211
          have h212 : LT E B E B := by subst h210; exact h126
          have h213 : ¬(LT E B E B) := «lemma:trichotomy2» E B E B h212
          exact h213 h212
        exact Classical.byContradiction hf
      exact h214
    · have h217 : BE R B P := «axiom:betweennesssymmetry» P B R h216
      have h218 : BE B P D := h105
      have h219 : BE R B D := «lemma:3.6b» R B P D h217 h114
      have h220 : NC E B D := («lemma:NCorder» E D B h4).2.2.2.1
      have h221 : EE E B E D := h16
      have h222 : TR E B D := h220
      have h223 : LT E D E R := «lemma:outsideisosceles» E B D R h222 h221 h219
      have h224 : EE E D E B := «lemma:congruencesymmetric» E B E D h221
      have h225 : LT E B E R := «lemma:lessthancongruence2» E D E R E B h223 h224
      have h226 : BE C R G := h109.1
      have h227 : EE E G E C := h124
      have h228 : NC E G C := h122
      have h229 : TR E G C := h228
      have h230 : LT E R E C := «lemma:insideisosceles» E G C R h229 h227 h115
      have h231 : LT E R E B := «lemma:lessthancongruence» E R E C E B h230 h14
      have h234 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h232
          have h233 : ¬(LT E B E R) := «lemma:trichotomy2» E R E B h231
          exact h233 h225
        exact Classical.byContradiction hf
      exact h234
  exact h236

end Euclid
