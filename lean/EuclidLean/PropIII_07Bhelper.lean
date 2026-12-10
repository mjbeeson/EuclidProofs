import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_III_02converse
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_circleNC
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_oncircle
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper» (J E D A F G H : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE A E F) (h4 : ON G J) (h5 : ON H J) (h6 : ON A J) (h7 : NE G H) (h8 : EE F G F H) (h9 : NC A H D) :
    ¬(CR A G H D) := by
  have h10 : NE E D := («lemma:betweennotequal» A E D h2).1
  have h11 : EE E G E D := «lemma:oncircle» J E E D G h1 h10 h4
  have h12 : NE A E := («lemma:betweennotequal» A E F h3).2.1
  have h13 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h3))) h12
  have h14 : E = E := «cn:equalityreflexive» E
  have h15 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl h14)) h12
  have h16 : NE E F := («lemma:betweennotequal» A E F h3).1
  have h20 : ¬(EE A F A E) := by
    intro h17
    have h18 : F = E := «lemma:layoffunique» A E F E h13 h15 h17
    have h19 : E = F := «lemma:equalitysymmetric» F E h18
    exact h16 h19
  have h208 : ¬(CR A G H D) := by
    intro h21
    obtain ⟨P, h22⟩ := id h21
    have h23 : BE A P G := h22.1
    have h24 : BE H P D := h22.2
    have h25 : BE A E D := h2
    have h26 : NC H D A := («lemma:NCorder» A H D h9).2.1
    obtain ⟨Q, h27⟩ := «postulate:Pasch-inner» H P D A E h24 h25 h26
    have h28 : BE H Q E := h27.1
    have h29 : BE A Q P := h27.2
    have h30 : BE Q P G := «lemma:3.6a» A Q P G h29 h23
    have h31 : BE G P Q := «axiom:betweennesssymmetry» Q P G h30
    have h80 : NC H E G := by
      have hf : (CO H E G) → False := by
        intro h32
        have h33 : CO H Q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))
        have h34 : CO H E Q := («lemma:collinearorder» H Q E h33).2.2.2.1
        have h35 : NE H E := («lemma:betweennotequal» H Q E h28).2.2
        have h36 : CO E Q G := «lemma:collinear4» H E Q G h34 h32 h35
        have h37 : CO Q G E := («lemma:collinearorder» E Q G h36).2.1
        have h38 : CO Q P G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))
        have h39 : CO A Q P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
        have h40 : CO P Q A := («lemma:collinearorder» A Q P h39).2.2.2.2
        have h41 : CO P Q G := («lemma:collinearorder» Q P G h38).1
        have h42 : NE P Q := («lemma:betweennotequal» G P Q h31).1
        have h43 : CO Q A G := «lemma:collinear4» P Q A G h40 h41 h42
        have h44 : CO Q G A := («lemma:collinearorder» Q A G h43).2.2.2.1
        have h45 : NE Q G := («lemma:betweennotequal» Q P G h30).2.2
        have h46 : CO G A E := «lemma:collinear4» Q G A E h44 h37 h45
        have h47 : CO A E G := («lemma:collinearorder» G A E h46).2.1
        have h48 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
        have h49 : CO E A G := («lemma:collinearorder» A E G h47).1
        have h50 : CO E A D := («lemma:collinearorder» A E D h48).1
        have h51 : NE A E := («lemma:betweennotequal» A E D h25).2.1
        have h52 : NE E A := «lemma:inequalitysymmetric» A E h51
        have h53 : CO A G D := «lemma:collinear4» E A G D h49 h50 h52
        have h54 : NE A G := («lemma:betweennotequal» A P G h23).2.2
        have h55 : EE E A E D := «lemma:oncircle» J E E D A h1 h10 h6
        have h56 : EE E G E D := h11
        have h57 : EE E D E G := «lemma:congruencesymmetric» E G E D h56
        have h58 : EE E A E G := «lemma:congruencetransitive» E A E D E G h55 h57
        have h59 : NE A D := («lemma:betweennotequal» A E D h25).2.2
        have h60 : NE A G := («lemma:betweennotequal» A P G h23).2.2
        have h64 : D = G := by
          have hf : (NE D G) → False := by
            intro h61
            have h62 : NC A D G := «lemma:circleNC» E A D G h55 h58 h51 h59 h60 h61
            have h63 : NC A G D := («lemma:NCorder» A D G h62).2.2.2.1
            exact nc_co_false h63 h53
          exact Classical.byContradiction hf
        have h65 : G = D := «lemma:equalitysymmetric» D G h64
        have h66 : CO A Q G := («lemma:collinearorder» Q A G h43).1
        have h67 : CO A Q D := by subst h64; exact h66
        have h68 : CO A D E := («lemma:collinearorder» E A D h50).2.1
        have h69 : CO A D Q := («lemma:collinearorder» A Q D h67).2.2.2.1
        have h70 : NE A D := («lemma:betweennotequal» A E D h25).2.2
        have h71 : CO D E Q := «lemma:collinear4» A D E Q h68 h69 h70
        have h72 : CO Q E D := («lemma:collinearorder» D E Q h71).2.2.2.2
        have h73 : CO Q E H := («lemma:collinearorder» H Q E h33).2.1
        have h74 : NE Q E := («lemma:betweennotequal» H Q E h28).1
        have h75 : CO E D H := «lemma:collinear4» Q E D H h72 h73 h74
        have h76 : CO E D A := («lemma:collinearorder» A E D h48).2.1
        have h77 : NE E D := («lemma:betweennotequal» A E D h25).1
        have h78 : CO D H A := «lemma:collinear4» E D H A h75 h76 h77
        have h79 : CO A H D := («lemma:collinearorder» D H A h78).2.2.2.2
        exact nc_co_false h9 h79
      exact nc_of_not_co hf
    obtain ⟨M, h81⟩ := «postulate:Pasch-outer» G P Q H E h31 h28 h80
    have h82 : BE G M E := h81.1
    have h83 : BE H P M := h81.2
    have h84 : EE E D E D := «cn:congruencereflexive» E D
    have h85 : ON D J := ⟨E, D, E, h1, h84, h10⟩
    have h86 : NE H D := («lemma:NCdistinct» H D A h26).1
    have h87 : CO H P M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h83))))
    have h88 : CO H P D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))
    have h89 : CO P H M := («lemma:collinearorder» H P M h87).1
    have h90 : CO P H D := («lemma:collinearorder» H P D h88).1
    have h91 : NE H P := («lemma:betweennotequal» H P M h83).2.1
    have h92 : NE P H := «lemma:inequalitysymmetric» H P h91
    have h93 : CO H M D := «lemma:collinear4» P H M D h89 h90 h92
    have h94 : CO H D M := («lemma:collinearorder» H M D h93).2.2.2.1
    have h95 : BE E M G := «axiom:betweennesssymmetry» G M E h82
    have h96 : EE E M E M := «cn:congruencereflexive» E M
    have h97 : LT E M E G := ⟨M, h95, h96⟩
    have h98 : LT E M E D := «lemma:lessthancongruence» E M E G E D h97 h11
    have h99 : IC M J := ⟨E, E, D, h1, Or.inr (h98)⟩
    have h100 : BE H M D := «lemma:III.02converse» J E E D H D M h1 h10 h5 h85 h86 h94 h99
    have h101 : BE D M H := «axiom:betweennesssymmetry» H M D h100
    have h102 : NE H E := («lemma:betweennotequal» H Q E h28).2.2
    have h103 : NE E H := «lemma:inequalitysymmetric» H E h102
    have h104 : G = G := «cn:equalityreflexive» G
    have h105 : D = D := «cn:equalityreflexive» D
    have h106 : NE E D := («lemma:betweennotequal» A E D h25).1
    have h107 : NE E G := («lemma:NCdistinct» H E G h80).2.1
    have h108 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl h104)) h107
    have h109 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h105)) h106
    have h110 : EE E D E D := «cn:congruencereflexive» E D
    have h111 : EE E G E G := «cn:congruencereflexive» E G
    have h112 : NE A G := («lemma:betweennotequal» A P G h23).2.2
    have h113 : NE G A := «lemma:inequalitysymmetric» A G h112
    have h114 : CO P D H := («lemma:collinearorder» H P D h88).2.1
    have h115 : CO A P G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
    have h116 : CO P G A := («lemma:collinearorder» A P G h115).2.1
    have h122 : NE G D := by
      intro h117
      have h118 : CO P D A := by subst h117; exact h116
      have h119 : NE P D := («lemma:betweennotequal» H P D h24).1
      have h120 : CO D H A := «lemma:collinear4» P D H A h114 h118 h119
      have h121 : CO A H D := («lemma:collinearorder» D H A h120).2.2.2.2
      exact nc_co_false h9 h121
    have h123 : NE A D := («lemma:betweennotequal» A E D h25).2.2
    have h124 : NE A G := h112
    have h125 : NE D G := «lemma:inequalitysymmetric» G D h122
    have h126 : NE A E := («lemma:betweennotequal» A E D h25).2.1
    have h127 : EE E A E D := «lemma:oncircle» J E E D A h1 h106 h6
    have h128 : EE E G E D := «lemma:oncircle» J E E D G h1 h106 h4
    have h129 : EE E D E G := «lemma:congruencesymmetric» E G E D h128
    have h130 : EE E A E G := «lemma:congruencetransitive» E A E D E G h127 h129
    have h131 : NC A D G := «lemma:circleNC» E A D G h127 h130 h126 h123 h124 h125
    have h139 : NC D E G := by
      have hf : (CO D E G) → False := by
        intro h132
        have h133 : CO E D G := («lemma:collinearorder» D E G h132).1
        have h134 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
        have h135 : CO E D A := («lemma:collinearorder» A E D h134).2.1
        have h136 : NE E D := («lemma:betweennotequal» A E D h25).1
        have h137 : CO D G A := «lemma:collinear4» E D G A h133 h135 h136
        have h138 : CO A D G := («lemma:collinearorder» D G A h137).2.2.1
        exact nc_co_false h131 h138
      exact nc_of_not_co hf
    have h140 : EA D E G D E G := «lemma:equalanglesreflexive» D E G h139
    have h141 : D = D := «cn:equalityreflexive» D
    have h142 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h141)) h106
    have h143 : RA E G M := «lemma:ray4» E M G (Or.inl h95) h107
    have h144 : EA D E G D E M := «lemma:equalangleshelper» D E G D E G D M h140 h142 h143
    have h145 : RA E G M := «lemma:ray4» E M G (Or.inl h95) h107
    have h146 : H = H := «cn:equalityreflexive» H
    have h147 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl h146)) h103
    have h148 : BE D M H := «axiom:betweennesssymmetry» H M D h100
    have h149 : AO D E G D E H := ⟨D, M, H, h148, h142, h147, h144⟩
    have h150 : EE F G F H := h8
    have h151 : EE F H F G := «lemma:congruencesymmetric» F G F H h150
    have h152 : EE H F G F := («lemma:congruenceflip» F H F G h151).1
    have h153 : EE E H E D := «lemma:oncircle» J E E D H h1 h106 h5
    have h154 : EE E G E D := «lemma:oncircle» J E E D G h1 h106 h4
    have h155 : EE E D E G := «lemma:congruencesymmetric» E G E D h154
    have h156 : EE E H E G := «lemma:congruencetransitive» E H E D E G h153 h155
    have h157 : EE H E G E := («lemma:congruenceflip» E H E G h156).1
    have h159 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h3))) h126
    have h160 : RA A E D := «lemma:ray4» A D E (Or.inr (Or.inr (h25))) h126
    have h161 : G = G := «cn:equalityreflexive» G
    have h162 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl h161)) h107
    have h163 : NC D E G := h139
    have h171 : NC D E H := by
      have hf : (CO D E H) → False := by
        intro h164
        have h165 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
        have h166 : CO E D A := («lemma:collinearorder» A E D h165).2.1
        have h167 : CO E D H := («lemma:collinearorder» D E H h164).1
        have h168 : NE E D := («lemma:betweennotequal» A E D h25).1
        have h169 : CO D A H := «lemma:collinear4» E D A H h166 h167 h168
        have h170 : CO A H D := («lemma:collinearorder» D A H h169).2.1
        exact nc_co_false h9 h170
      exact nc_of_not_co hf
    have h172 : EA D E H D E H := «lemma:equalanglesreflexive» D E H h171
    have h173 : EA D E G D E G := «lemma:equalanglesreflexive» D E G h163
    have h174 : BE A E F := h3
    have h175 : BE A E D := h2
    have h176 : RA E D F := ⟨A, h174, h175⟩
    have h177 : RA E H H := h147
    have h178 : RA E G G := h108
    have h179 : EA D E H F E H := «lemma:equalangleshelper» D E H D E H F H h172 h176 h177
    have h180 : EA D E G F E G := «lemma:equalangleshelper» D E G D E G F G h173 h176 h178
    have h181 : EA F E G D E G := «lemma:equalanglessymmetric» D E G F E G h180
    have h182 : EA F E H D E H := «lemma:equalanglessymmetric» D E H F E H h179
    have h183 : AO D E G D E H := h149
    have h184 : AO F E G D E H := «lemma:angleorderrespectscongruence2» D E G D E H F E G h183 h181
    have h185 : AO F E G F E H := «lemma:angleorderrespectscongruence» F E G D E H F E H h184 h182
    have h193 : NC F E G := by
      have hf : (CO F E G) → False := by
        intro h186
        have h187 : CO E D F := «lemma:rayimpliescollinear» E D F h176
        have h188 : CO F E D := («lemma:collinearorder» E D F h187).2.2.1
        have h189 : NE F E := «lemma:inequalitysymmetric» E F h16
        have h190 : CO E G D := «lemma:collinear4» F E G D h186 h188 h189
        have h191 : CO D E G := («lemma:collinearorder» E G D h190).2.2.1
        have h192 : NC D E G := h139
        exact nc_co_false h192 h191
      exact nc_of_not_co hf
    have h194 : RA E H H := h147
    have h195 : RA E G G := h108
    have h196 : F = F := «cn:equalityreflexive» F
    have h197 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h196)) h16
    have h198 : EE E D E G := «lemma:congruencesymmetric» E G E D h154
    have h199 : EE E G E D := «lemma:oncircle» J E E D G h1 h106 h4
    have h200 : EE G F H F := «lemma:congruencesymmetric» H F G F h152
    have h201 : EE E F E F := «cn:congruencereflexive» E F
    have h202 : EE F H F G := («lemma:congruenceflip» H F G F h152).1
    have h203 : EE E G E H := «lemma:congruencesymmetric» E H E G h156
    have h204 : EE F G F H := h8
    have h205 : EA F E G F E H := ⟨F, G, F, H, h197, h195, h197, h194, h201, h203, h204, h193⟩
    have h206 : AO F E G F E G := «lemma:angleorderrespectscongruence» F E G F E H F E G h185 h205
    have h207 : ¬(AO F E G F E G) := «lemma:angletrichotomy» F E G F E G h206
    exact h207 h206
  exact h208

end Euclid
