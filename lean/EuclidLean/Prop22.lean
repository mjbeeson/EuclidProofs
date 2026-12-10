import EuclidLean.Basic
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthannotequal
import EuclidLean.L_ondiameter
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_subtractequals
import EuclidLean.L_together
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:22» (A a B b C c F E : 𝕄) (h1 : TG A a B b C c) (h2 : TG A a C c B b) (h3 : TG B b C c A a) (h4 : NE F E) :
    ∃ X Y, (EE F X B b) ∧ (EE F Y A a) ∧ (EE X Y C c) ∧ (RA F E X) ∧ (TR F X Y) := by
  obtain ⟨P, h5⟩ := id h1
  have h6 : BE A a P := h5.1
  have h7 : EE a P B b := h5.2.1
  have h8 : LT C c A P := h5.2.2
  have h9 : NE A a := («lemma:betweennotequal» A a P h6).2.1
  have h10 : NE a P := («lemma:betweennotequal» A a P h6).1
  have h11 : NE B b := «axiom:nocollapse» a P B b h10 h7
  have h12 : NE C c := («lemma:lessthannotequal» C c A P h8).1
  obtain ⟨G, h13⟩ := «lemma:layoff» F E B b h4 h11
  have h14 : RA F E G := h13.1
  have h15 : EE F G B b := h13.2
  have h16 : EE B b F G := «lemma:congruencesymmetric» F G B b h15
  have h17 : NE F G := «axiom:nocollapse» B b F G h11 h16
  have h18 : NE G F := «lemma:inequalitysymmetric» F G h17
  obtain ⟨H, h19⟩ := «lemma:extension» F G C c h17 h12
  have h20 : BE F G H := h19.1
  obtain ⟨D, h21⟩ := «lemma:extension» G F A a h18 h9
  have h22 : BE G F D := h21.1
  have h23 : EE F D A a := h21.2
  have h24 : EE D F A a := («lemma:congruenceflip» F D A a h23).2.1
  have h25 : BE D F G := «axiom:betweennesssymmetry» G F D h22
  have h26 : NE F D := («lemma:betweennotequal» G F D h22).1
  have h27 : NE G H := («lemma:betweennotequal» F G H h20).1
  obtain ⟨L, h28⟩ := «postulate:Euclid3» F D h26
  obtain ⟨R, h29⟩ := «postulate:Euclid3» G H h27
  have h30 : EE G H G H := «cn:congruencereflexive» G H
  have h31 : ON H R := ⟨G, H, G, h29, h30, h27⟩
  have h32 : EE F G B b := h13.2
  have h33 : EE G H C c := h19.2
  have h34 : EE D F A a := h24
  have h35 : TG B b C c A a := h3
  have h36 : LT D F F H := («lemma:together» B b C c A a F G H D F h35 h32 h33 h20 h34).1
  obtain ⟨M, h37⟩ := id h36
  have h38 : BE F M H := h37.1
  have h39 : EE F M D F := h37.2
  have h40 : EE D F A a := h24
  have h41 : EE F M A a := «lemma:congruencetransitive» F M D F A a h39 h40
  have h42 : EE A a F M := «lemma:congruencesymmetric» F M A a h41
  have h43 : EE A a F D := «lemma:congruencesymmetric» F D A a h23
  have h44 : EE F M F D := «cn:congruencetransitive» A a F M F D h42 h43
  have h45 : OC H L := ⟨M, F, F, D, h28, h38, h44⟩
  have h46 : TG A a B b C c := h1
  have h47 : EE D F A a := h24
  have h48 : EE F G B b := h13.2
  have h49 : BE D F G := h25
  have h50 : EE C c C c := «cn:congruencereflexive» C c
  have h51 : LT C c D G := («lemma:together» A a B b C c D F G C c h46 h47 h48 h49 h50).1
  have h52 : EE D G G D := «cn:equalityreverse» D G
  have h53 : LT C c G D := «lemma:lessthancongruence» C c D G G D h51 h52
  obtain ⟨N, h54⟩ := id h53
  have h55 : BE G N D := h54.1
  have h56 : BE D F G := h25
  have h57 : BE F G H := h19.1
  have h58 : BE D F H := «lemma:3.7b» D F G H h56 h57
  have h59 : BE F M H := h37.1
  have h60 : BE D F M := «axiom:innertransitivity» D F H M h58 h59
  have h61 : EE F D A a := («lemma:congruenceflip» D F A a h47).2.1
  have h62 : BE D N G := «axiom:betweennesssymmetry» G N D h55
  have h63 : NE F M := («lemma:betweennotequal» D F M h60).1
  obtain ⟨J, h64⟩ := «lemma:extension» F M C c h63 h12
  have h65 : BE F M J := h64.1
  have h66 : BE D F M := h60
  have h67 : BE D F J := «lemma:3.7b» D F M J h66 h65
  have h68 : EE F G B b := h13.2
  have h69 : EE F M A a := h41
  have h70 : EE M J C c := h64.2
  have h71 : TG A a C c B b := h2
  have h72 : (LT F G F J) ∧ (NE A a) ∧ (NE C c) ∧ (NE B b) := «lemma:together» A a C c B b F M J F G h71 h69 h70 h65 h68
  have h73 : LT F G F J := h72.1
  obtain ⟨Q, h74⟩ := id h73
  have h75 : BE F Q J := h74.1
  have h76 : EE F Q F G := h74.2
  have h77 : NE F J := («lemma:betweennotequal» D F J h67).1
  have h78 : RA F J Q := «lemma:ray4» F Q J (Or.inl h75) h77
  have h79 : BE D F G := h25
  have h80 : BE D F J := h67
  have h81 : RA F G J := ⟨D, h80, h79⟩
  have h82 : RA F J G := «lemma:ray5» F G J h81
  have h83 : Q = G := «lemma:layoffunique» F J Q G h78 h82 h76
  have h84 : G = Q := «lemma:equalitysymmetric» Q G h83
  have h85 : BE F G J := by subst h83; exact h75
  have h86 : BE D F G := h25
  have h87 : BE D G J := «lemma:3.7a» D F G J h86 h85
  have h88 : EE G N C c := h54.2
  have h89 : EE M J C c := h64.2
  have h90 : EE C c M J := «lemma:congruencesymmetric» M J C c h89
  have h91 : EE G N M J := «lemma:congruencetransitive» G N C c M J h88 h90
  have h92 : EE N G M J := («lemma:congruenceflip» G N M J h91).2.1
  have h93 : BE D M J := «lemma:3.7a» D F M J h66 h65
  have h94 : BE D N G := h62
  have h95 : BE D N M := «lemma:subtractequals» D N G M J h94 h93 h92 h87
  have h96 : EE F M A a := h41
  have h97 : EE G N C c := h54.2
  have h98 : BE D F M := h60
  have h99 : EE F D F D := «cn:congruencereflexive» F D
  have h100 : IC N L := «lemma:ondiameter» L F F D D M N h28 h99 h44 h98 h95
  have h101 : EE C c G H := «lemma:congruencesymmetric» G H C c h33
  have h102 : EE C c G N := «lemma:congruencesymmetric» G N C c h97
  have h103 : EE G N G H := «cn:congruencetransitive» C c G N G H h102 h101
  have h104 : ON N R := ⟨G, H, G, h29, h103, h27⟩
  have h105 : ON H R := h31
  have h106 : OC H L := h45
  obtain ⟨K, h107⟩ := «postulate:circle-circle» L F F D N H R G G H h28 h100 h106 h29 h104 h105
  have h108 : ON K L := h107.1
  have h109 : ON K R := h107.2
  have h110 : EE F K F D := «axiom:circle-center-radius» L F F D K h28 h108
  have h111 : EE F K A a := «lemma:congruencetransitive» F K F D A a h110 h61
  have h112 : EE G K G H := «axiom:circle-center-radius» R G G H K h29 h109
  have h113 : EE G K C c := «lemma:congruencetransitive» G K G H C c h112 h33
  have h200 : NC F G K := by
    have hf : (CO F G K) → False := by
      intro h114
      have h115 : (F = G) ∨ (F = K) ∨ (G = K) ∨ (BE G F K) ∨ (BE F G K) ∨ (BE F K G) := h114
      have h199 : NC F G K := by
        rcases h115 with h117 | h122 | h130 | h138 | h160 | h180
        · have h120 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h118
              have h119 : NE F G := h17
              exact h119 h117
            exact nc_of_not_co hf
          exact h120
        · have h123 : EE F K A a := h111
          have h124 : NE A a := h9
          have h125 : EE A a F K := «lemma:congruencesymmetric» F K A a h123
          have h128 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h126
              have h127 : NE F K := «axiom:nocollapse» A a F K h124 h125
              exact h127 h122
            exact nc_of_not_co hf
          exact h128
        · have h131 : EE G K C c := h113
          have h132 : EE C c G K := «lemma:congruencesymmetric» G K C c h131
          have h136 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h133
              have h134 : NE C c := h12
              have h135 : NE G K := «axiom:nocollapse» C c G K h134 h132
              exact h135 h130
            exact nc_of_not_co hf
          exact h136
        · have h139 : BE K F G := «axiom:betweennesssymmetry» G F K h138
          have h140 : EE F K A a := h111
          have h141 : EE K F A a := («lemma:congruenceflip» F K A a h140).2.1
          have h142 : EE G K C c := h113
          have h143 : TG A a B b C c := h1
          obtain ⟨S, h144⟩ := id h143
          have h145 : EE a S B b := h144.2.1
          have h146 : LT C c A S := h144.2.2
          have h147 : EE A a K F := «lemma:congruencesymmetric» K F A a h141
          have h148 : EE a S F G := «lemma:congruencetransitive» a S B b F G h145 h16
          have h149 : BE A a S := h144.1
          have h150 : BE K F G := h139
          have h151 : EE A S K G := «cn:sumofparts» A a K F S G h147 h148 h149 h150
          have h152 : EE A S G K := («lemma:congruenceflip» A S K G h151).2.2
          have h153 : LT C c G K := «lemma:lessthancongruence» C c A S G K h146 h152
          have h154 : EE C c G K := «lemma:congruencesymmetric» G K C c h142
          have h155 : LT G K G K := «lemma:lessthancongruence2» C c G K G K h153 h154
          have h158 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h156
              have h157 : ¬(LT G K G K) := «lemma:trichotomy2» G K G K h155
              exact h157 h155
            exact nc_of_not_co hf
          exact h158
        · have h161 : EE F K A a := h111
          have h162 : EE G K C c := h113
          have h163 : EE F G B b := h13.2
          have h164 : TG B b C c A a := h3
          obtain ⟨S, h165⟩ := id h164
          have h166 : BE B b S := h165.1
          have h167 : EE b S C c := h165.2.1
          have h168 : LT A a B S := h165.2.2
          have h169 : EE C c b S := «lemma:congruencesymmetric» b S C c h167
          have h170 : EE G K b S := «lemma:congruencetransitive» G K C c b S h162 h169
          have h171 : EE F K B S := «cn:sumofparts» F G B b K S h163 h170 h160 h166
          have h172 : EE A a F K := «lemma:congruencesymmetric» F K A a h161
          have h173 : LT F K B S := «lemma:lessthancongruence2» A a B S F K h168 h172
          have h174 : EE B S F K := «lemma:congruencesymmetric» F K B S h171
          have h175 : LT F K F K := «lemma:lessthancongruence» F K B S F K h173 h174
          have h178 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h176
              have h177 : ¬(LT F K F K) := «lemma:trichotomy2» F K F K h175
              exact h177 h175
            exact nc_of_not_co hf
          exact h178
        · have h181 : EE F K A a := h111
          have h182 : EE G K C c := h113
          have h183 : TG A a C c B b := h2
          obtain ⟨S, h184⟩ := id h183
          have h185 : BE A a S := h184.1
          have h186 : EE a S C c := h184.2.1
          have h187 : LT B b A S := h184.2.2
          have h188 : LT F G A S := «lemma:lessthancongruence2» B b A S F G h187 h16
          have h189 : EE C c a S := «lemma:congruencesymmetric» a S C c h186
          have h190 : EE G K a S := «lemma:congruencetransitive» G K C c a S h182 h189
          have h191 : EE K G a S := («lemma:congruenceflip» G K a S h190).2.1
          have h192 : EE F G A S := «cn:sumofparts» F K A a G S h181 h191 h180 h185
          have h193 : EE A S F G := «lemma:congruencesymmetric» F G A S h192
          have h194 : LT F G F G := «lemma:lessthancongruence» F G A S F G h188 h193
          have h197 : NC F G K := by
            have hf : (CO F G K) → False := by
              intro h195
              have h196 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h194
              exact h196 h194
            exact nc_of_not_co hf
          exact h197
      exact nc_co_false h199 h114
    exact nc_of_not_co hf
  have h201 : TR F G K := h200
  have h202 : (EE F G B b) ∧ (EE F K A a) ∧ (EE G K C c) ∧ (RA F E G) ∧ (TR F G K) := ⟨h15, h111, h113, h14, h201⟩
  exact ⟨G, K, h202⟩

end Euclid
