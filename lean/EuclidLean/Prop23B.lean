import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_9_5
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_rightangleNC
import EuclidLean.L_supplements
import EuclidLean.Prop04
import EuclidLean.Prop11B
import EuclidLean.Prop12
import EuclidLean.Prop23

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:23B» (A B D C E P : 𝕄) (h1 : NE A B) (h2 : NC D C E) (h3 : NC A B P) :
    ∃ X Y, (RA A B Y) ∧ (EA X A Y D C E) ∧ (OS X A B P) := by
  have h4 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨F, G, h5⟩ := «proposition:23» A B D C E h1 h2
  have h6 : RA A B G := h5.1
  have h7 : NE A G := «lemma:raystrict» A B G h6
  have h8 : EA F A G D C E := h5.2
  have h22 : NC A B F := by
    have hf : (CO A B F) → False := by
      intro h9
      have h10 : EA D C E F A G := «lemma:equalanglessymmetric» F A G D C E h8
      have h11 : NC F A G := «lemma:equalanglesNC» D C E F A G h10
      have h12 : CO A B G := «lemma:rayimpliescollinear» A B G h6
      have h13 : CO B F G := «lemma:collinear4» A B F G h9 h12 h1
      have h14 : CO B F A := («lemma:collinearorder» A B F h9).2.1
      have h19 : NE F B := by
        intro h15
        have h16 : RA A F G := by subst h15; exact h6
        have h17 : CO A F G := «lemma:rayimpliescollinear» A F G h16
        have h18 : CO F A G := («lemma:collinearorder» A F G h17).1
        exact nc_co_false h11 h18
      have h20 : NE B F := «lemma:inequalitysymmetric» F B h19
      have h21 : CO F A G := «lemma:collinear4» B F A G h14 h13 h20
      exact nc_co_false h11 h21
    exact nc_of_not_co hf
  obtain ⟨H, h23⟩ := «proposition:12» A B F h1 h22
  obtain ⟨J, h24⟩ := id h23
  have h25 : CO A B H := h24.2.1
  have h26 : RR J H F := h24.2.2.2
  have h27 : NC J H F := «lemma:rightangleNC» J H F h26
  have h31 : NE F H := by
    intro h28
    have h29 : CO A B F := by subst h28; exact h25
    have h30 : NC A B F := h22
    exact nc_co_false h30 h29
  have h34 : NE J H := by
    intro h32
    have h33 : CO J H F := Or.inl h32
    exact nc_co_false h27 h33
  have h35 : NE H J := «lemma:inequalitysymmetric» J H h34
  obtain ⟨T, h36⟩ := «lemma:extension» J H H J h34 h35
  have h37 : BE J H T := h36.1
  have h38 : CO J H T := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h37))))
  have h39 : CO A B J := h24.2.2.1
  have h40 : CO A B H := h24.2.1
  have h41 : CO B J H := «lemma:collinear4» A B J H h39 h40 h1
  have h42 : NE J T := («lemma:betweennotequal» J H T h37).2.2
  have h43 : CO H J B := («lemma:collinearorder» B J H h41).2.2.2.2
  have h44 : CO H J T := («lemma:collinearorder» J H T h38).1
  have h45 : NE J H := («lemma:betweennotequal» J H T h37).2.1
  have h46 : NE H J := «lemma:inequalitysymmetric» J H h45
  have h47 : CO J B T := «lemma:collinear4» H J B T h43 h44 h46
  have h48 : CO J T B := («lemma:collinearorder» J B T h47).2.2.2.1
  have h49 : CO B A J := («lemma:collinearorder» A B J h39).1
  have h50 : CO B A H := («lemma:collinearorder» A B H h40).1
  have h51 : CO A J H := «lemma:collinear4» B A J H h49 h50 h4
  have h52 : CO H J A := («lemma:collinearorder» A J H h51).2.2.2.2
  have h53 : CO J A T := «lemma:collinear4» H J A T h52 h44 h46
  have h54 : CO J T A := («lemma:collinearorder» J A T h53).2.2.2.1
  have h58 : NC J T P := by
    have hf : (CO J T P) → False := by
      intro h55
      have h56 : CO J T P := h55
      have h57 : CO A B P := «lemma:collinear5» J T A B P h42 h54 h48 h56
      exact nc_co_false h3 h57
    exact nc_of_not_co hf
  obtain ⟨Q, h59⟩ := «proposition:11B» J H T P h37 h58
  have h60 : RR J H Q := h59.1
  have h61 : NC J H Q := «lemma:rightangleNC» J H Q h60
  have h64 : NE H Q := by
    intro h62
    have h63 : CO J H Q := Or.inr (Or.inr (Or.inl h62))
    exact nc_co_false h61 h63
  have h67 : NE H F := by
    intro h65
    have h66 : CO J H F := Or.inr (Or.inr (Or.inl h65))
    exact nc_co_false h27 h66
  obtain ⟨S, h68⟩ := «lemma:layoff» H Q H F h64 h67
  have h69 : RA H Q S := h68.1
  have h70 : EE H S H F := h68.2
  have h71 : F = F := «cn:equalityreflexive» F
  have h72 : NE D C := («lemma:angledistinct» F A G D C E h8).2.2.2.1
  have h73 : NE C D := «lemma:inequalitysymmetric» D C h72
  have h74 : NE C E := («lemma:angledistinct» F A G D C E h8).2.2.2.2.1
  have h75 : RR J H F := h24.2.2.2
  have h76 : CO J H A := («lemma:collinearorder» H J A h52).1
  have h77 : RR J H Q := h59.1
  have h78 : RR J H S := «lemma:8.3» J H Q S h77 h69
  have h79 : RR S H J := «lemma:8.2» J H S h78
  have h80 : EA J H F J H S := «lemma:Euclid4» J H F J H S h75 h78
  have h81 : S = S := «cn:equalityreflexive» S
  have h82 : NE H S := («lemma:angledistinct» J H F J H S h80).2.2.2.2.1
  have h211 : EA F A G S A G := by
    have hor : (A = H) ∨ (NE A H) := Classical.byCases (fun h : A = H => Or.inl h) (fun h => Or.inr h)
    rcases hor with h84 | h102
    · have h85 : NE A G := h7
      have h86 : RR J A F := by subst h84; exact h26
      have h87 : RR J A S := by subst h84; exact h78
      have h88 : CO A B H := h24.2.1
      have h89 : CO A B J := h24.2.2.1
      have h90 : CO A B G := «lemma:rayimpliescollinear» A B G h6
      have h91 : CO J H G := «lemma:collinear5» A B J H G h1 h89 h88 h90
      have h92 : CO J A G := by subst h84; exact h91
      have h93 : RR J A F := h86
      have h94 : NE G A := «lemma:inequalitysymmetric» A G h85
      have h95 : RR G A F := «lemma:collinearright» J A F G h93 h92 h94
      have h96 : RR F A G := «lemma:8.2» G A F h95
      have h97 : RR J A S := h87
      have h98 : RR G A S := «lemma:collinearright» J A S G h97 h92 h94
      have h99 : RR S A G := «lemma:8.2» G A S h98
      have h100 : EA F A G S A G := «lemma:Euclid4» F A G S A G h96 h99
      exact h100
    · have h103 : EE F H S H := («lemma:doublereverse» H S H F h70).1
      have h104 : RR J H F := h24.2.2.2
      have h105 : RR A H F := «lemma:collinearright» J H F A h104 h76 h102
      have h106 : RR F H A := «lemma:8.2» A H F h105
      have h107 : RR S H J := h79
      have h108 : RR J H S := «lemma:8.2» S H J h107
      have h109 : RR A H S := «lemma:collinearright» J H S A h108 h76 h102
      have h110 : EA A H F A H S := «lemma:Euclid4» A H F A H S h105 h109
      have h111 : NC F H A := «lemma:rightangleNC» F H A h106
      have h112 : EA F H A A H F := «lemma:ABCequalsCBA» F H A h111
      have h113 : EA F H A A H S := «lemma:equalanglestransitive» F H A A H F A H S h112 h110
      have h114 : NC A H S := «lemma:rightangleNC» A H S h109
      have h115 : EA A H S S H A := «lemma:ABCequalsCBA» A H S h114
      have h116 : EA F H A S H A := «lemma:equalanglestransitive» F H A A H S S H A h113 h115
      have h117 : EE H F H S := («lemma:congruenceflip» F H S H h103).1
      have h118 : EE H A H A := «cn:congruencereflexive» H A
      have h121 : NC S H A := by
        have hf : (CO S H A) → False := by
          intro h119
          have h120 : CO A H S := («lemma:collinearorder» S H A h119).2.2.2.2
          exact nc_co_false h114 h120
        exact nc_of_not_co hf
      have h122 : (EE F A S A) ∧ (EA H F A H S A) ∧ (EA H A F H A S) := «proposition:04» H F H S A A h117 h118 h116
      have h123 : EA H A F H A S := h122.2.2
      have h126 : NC F A H := by
        have hf : (CO F A H) → False := by
          intro h124
          have h125 : CO F H A := («lemma:collinearorder» F A H h124).2.2.2.1
          exact nc_co_false h111 h125
        exact nc_of_not_co hf
      have h127 : EA F A H H A F := «lemma:ABCequalsCBA» F A H h126
      have h130 : NC H A S := by
        have hf : (CO H A S) → False := by
          intro h128
          have h129 : CO S H A := («lemma:collinearorder» H A S h128).2.2.1
          exact nc_co_false h121 h129
        exact nc_of_not_co hf
      have h131 : EA H A S S A H := «lemma:ABCequalsCBA» H A S h130
      have h132 : EA F A H H A S := «lemma:equalanglestransitive» F A H H A F H A S h127 h123
      have h133 : EA F A H S A H := «lemma:equalanglestransitive» F A H H A S S A H h132 h131
      have h134 : RA A B G := h5.1
      have h135 : CO A B H := h24.2.1
      have h136 : A = A := «cn:equalityreflexive» A
      have h137 : CO A B A := Or.inr (Or.inl h136)
      have h138 : CO A B G := «lemma:rayimpliescollinear» A B G h134
      have h146 : CO G H A := by
        have hor : (G = H) ∨ (NE G H) := Classical.byCases (fun h : G = H => Or.inl h) (fun h => Or.inr h)
        rcases hor with h140 | h143
        · have h141 : CO G H A := Or.inl h140
          exact h141
        · have h144 : CO G H A := «lemma:collinear5» A B G H A h1 h138 h135 h137
          exact h144
      have h147 : NE F A := («lemma:angledistinct» F A H S A H h133).1
      have h148 : NE A F := «lemma:inequalitysymmetric» F A h147
      have h149 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl h71)) h148
      have h150 : NE S A := («lemma:angledistinct» F A H S A H h133).2.2.2.1
      have h151 : NE A S := «lemma:inequalitysymmetric» S A h150
      have h152 : RA A S S := «lemma:ray4» A S S (Or.inr (Or.inl h81)) h151
      have h153 : (G = H) ∨ (G = A) ∨ (H = A) ∨ (BE H G A) ∨ (BE G H A) ∨ (BE G A H) := h146
      have h209 : EA F A G S A G := by
        rcases h153 with h155 | h160 | h167 | h172 | h186 | h200
        · have h158 : EA F A G S A G := by
            have hf : (¬(EA F A G S A G)) → False := by
              intro h156
              have h157 : EA F A G S A G := by subst h155; exact h133
              exact h156 h157
            exact Classical.byContradiction hf
          exact h158
        · have h165 : EA F A G S A G := by
            have hf : (¬(EA F A G S A G)) → False := by
              intro h161
              have h162 : RA A B G := h5.1
              have h163 : NE A G := «lemma:raystrict» A B G h162
              have h164 : NE G A := «lemma:inequalitysymmetric» A G h163
              exact h164 h160
            exact Classical.byContradiction hf
          exact h165
        · have h170 : EA F A G S A G := by
            have hf : (¬(EA F A G S A G)) → False := by
              intro h168
              have h169 : NE H A := «lemma:inequalitysymmetric» A H h102
              exact h169 h167
            exact Classical.byContradiction hf
          exact h170
        · have h173 : BE A G H := «axiom:betweennesssymmetry» H G A h172
          have h174 : RA A H G := «lemma:ray4» A G H (Or.inl h173) h102
          have h175 : EA F A H F A H := «lemma:equalanglesreflexive» F A H h126
          have h178 : NC S A H := by
            have hf : (CO S A H) → False := by
              intro h176
              have h177 : CO S H A := («lemma:collinearorder» S A H h176).2.2.2.1
              exact nc_co_false h121 h177
            exact nc_of_not_co hf
          have h179 : EA S A H S A H := «lemma:equalanglesreflexive» S A H h178
          have h180 : EA F A H F A G := «lemma:equalangleshelper» F A H F A H F G h175 h149 h174
          have h181 : EA S A H S A G := «lemma:equalangleshelper» S A H S A H S G h179 h152 h174
          have h182 : EA F A G F A H := «lemma:equalanglessymmetric» F A H F A G h180
          have h183 : EA F A G S A H := «lemma:equalanglestransitive» F A G F A H S A H h182 h133
          have h184 : EA F A G S A G := «lemma:equalanglestransitive» F A G S A H S A G h183 h181
          exact h184
        · have h187 : BE A H G := «axiom:betweennesssymmetry» G H A h186
          have h188 : RA A H G := «lemma:ray4» A G H (Or.inr (Or.inr (h187))) h102
          have h189 : EA F A H F A H := «lemma:equalanglesreflexive» F A H h126
          have h192 : NC S A H := by
            have hf : (CO S A H) → False := by
              intro h190
              have h191 : CO S H A := («lemma:collinearorder» S A H h190).2.2.2.1
              exact nc_co_false h121 h191
            exact nc_of_not_co hf
          have h193 : EA S A H S A H := «lemma:equalanglesreflexive» S A H h192
          have h194 : EA F A H F A G := «lemma:equalangleshelper» F A H F A H F G h189 h149 h188
          have h195 : EA S A H S A G := «lemma:equalangleshelper» S A H S A H S G h193 h152 h188
          have h196 : EA F A G F A H := «lemma:equalanglessymmetric» F A H F A G h194
          have h197 : EA F A G S A H := «lemma:equalanglestransitive» F A G F A H S A H h196 h133
          have h198 : EA F A G S A G := «lemma:equalanglestransitive» F A G S A H S A G h197 h195
          exact h198
        · have h201 : BE H A G := «axiom:betweennesssymmetry» G A H h200
          have h202 : RA A F F := h149
          have h203 : SU H A F F G := ⟨h202, h201⟩
          have h204 : SU H A S S G := ⟨h152, h201⟩
          have h205 : EA F A H S A H := h133
          have h206 : EA H A F H A S := «lemma:equalanglesflip» F A H S A H h205
          have h207 : EA F A G S A G := «lemma:supplements» H A F H A S F G S G h206 h203 h204
          exact h207
      exact h209
  have h212 : EA S A G F A G := «lemma:equalanglessymmetric» F A G S A G h211
  have h213 : EA F A G D C E := h5.2
  have h214 : EA S A G D C E := «lemma:equalanglestransitive» S A G F A G D C E h212 h213
  have h215 : OS Q J T P := h59.2
  have h216 : RA H Q S := h68.1
  have h217 : RA H S Q := «lemma:ray5» H Q S h216
  have h218 : CO J T H := («lemma:collinearorder» H J T h44).2.1
  have h219 : OS S J T P := «lemma:9.5» Q J T P H S h215 h217 h218
  obtain ⟨M, h220⟩ := id h219
  have h221 : BE S M P := h220.1
  have h222 : CO J T M := h220.2.1
  have h223 : NC J T S := h220.2.2
  have h224 : CO A B J := h24.2.2.1
  have h225 : CO J T A := h54
  have h226 : CO J T B := h48
  have h227 : NE J T := h42
  have h228 : CO T A B := «lemma:collinear4» J T A B h225 h226 h227
  have h229 : CO A B T := («lemma:collinearorder» T A B h228).2.1
  have h230 : CO B A T := («lemma:collinearorder» A B T h229).1
  have h231 : CO A J T := «lemma:collinear4» B A J T h49 h230 h4
  have h232 : CO J T A := («lemma:collinearorder» A J T h231).2.1
  have h233 : CO B J T := «lemma:collinear4» A B J T h224 h229 h1
  have h234 : CO J T B := («lemma:collinearorder» B J T h233).2.1
  have h235 : NE J T := h42
  have h236 : CO A B M := «lemma:collinear5» J T A B M h235 h232 h234 h222
  have h241 : NC A B S := by
    have hf : (CO A B S) → False := by
      intro h237
      have h238 : CO A B J := h24.2.2.1
      have h239 : CO A B T := h229
      have h240 : CO J T S := «lemma:collinear5» A B J T S h1 h238 h239 h237
      exact nc_co_false h223 h240
    exact nc_of_not_co hf
  have h242 : OS S A B P := ⟨M, h221, h236, h241⟩
  have h243 : (RA A B G) ∧ (EA S A G D C E) ∧ (OS S A B P) := ⟨h6, h214, h242⟩
  exact ⟨S, G, h243⟩

end Euclid
