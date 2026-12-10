import EuclidLean.Basic
import EuclidLean.L_30helper
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop30A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30» (A B E F C D G H K : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G H K) (h4 : CO A B G) (h5 : CO E F H) (h6 : CO C D K) (h7 : NE A G) (h8 : NE E H) (h9 : NE C K) :
    PR A B C D := by
  obtain ⟨b, h10⟩ := «lemma:extension» A G A G h7 h7
  obtain ⟨f, h11⟩ := «lemma:extension» E H E H h8 h8
  obtain ⟨d, h12⟩ := «lemma:extension» C K C K h9 h9
  have h13 : BE A G b := h10.1
  have h14 : BE E H f := h11.1
  have h15 : BE C K d := h12.1
  have h16 : NC C D E := («lemma:parallelNC» C D E F h2).1
  have h17 : NE C D := («lemma:NCdistinct» C D E h16).1
  have h18 : CO A G b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h19 : CO G A b := («lemma:collinearorder» A G b h18).1
  have h20 : CO G A B := («lemma:collinearorder» A B G h4).2.2.1
  have h21 : NE G A := «lemma:inequalitysymmetric» A G h7
  have h22 : CO A b B := «lemma:collinear4» G A b B h19 h20 h21
  have h23 : CO B A b := («lemma:collinearorder» A b B h22).2.2.1
  have h24 : PR E F A B := «lemma:parallelsymmetric» A B E F h1
  have h25 : PR E F B A := («lemma:parallelflip» E F A B h24).2.1
  have h26 : NE A b := («lemma:betweennotequal» A G b h13).2.2
  have h27 : NE b A := «lemma:inequalitysymmetric» A b h26
  have h28 : PR E F b A := «lemma:collinearparallel» E F B A b h25 h23 h27
  have h29 : PR E F A b := («lemma:parallelflip» E F b A h28).2.1
  have h30 : PR A b E F := «lemma:parallelsymmetric» E F A b h29
  have h31 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h32 : CO H E f := («lemma:collinearorder» E H f h31).1
  have h33 : CO H E F := («lemma:collinearorder» E F H h5).2.2.1
  have h34 : NE H E := «lemma:inequalitysymmetric» E H h8
  have h35 : CO E f F := «lemma:collinear4» H E f F h32 h33 h34
  have h36 : CO F E f := («lemma:collinearorder» E f F h35).2.2.1
  have h37 : NE E f := («lemma:betweennotequal» E H f h14).2.2
  have h38 : NE f E := «lemma:inequalitysymmetric» E f h37
  have h39 : PR A b F E := («lemma:parallelflip» A b E F h30).2.1
  have h40 : PR A b f E := «lemma:collinearparallel» A b F E f h39 h36 h38
  have h41 : PR A b E f := («lemma:parallelflip» A b f E h40).2.1
  have h42 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h43 : CO K C d := («lemma:collinearorder» C K d h42).1
  have h44 : CO K C D := («lemma:collinearorder» C D K h6).2.2.1
  have h45 : NE K C := «lemma:inequalitysymmetric» C K h9
  have h46 : CO C d D := «lemma:collinear4» K C d D h43 h44 h45
  have h47 : CO D C d := («lemma:collinearorder» C d D h46).2.2.1
  have h48 : PR E F C D := «lemma:parallelsymmetric» C D E F h2
  have h49 : PR E F D C := («lemma:parallelflip» E F C D h48).2.1
  have h50 : NE C d := («lemma:betweennotequal» C K d h15).2.2
  have h51 : NE d C := «lemma:inequalitysymmetric» C d h50
  have h52 : PR E F d C := «lemma:collinearparallel» E F D C d h49 h47 h51
  have h53 : PR E F C d := («lemma:parallelflip» E F d C h52).2.1
  have h54 : PR C d E F := «lemma:parallelsymmetric» E F C d h53
  have h55 : PR C d F E := («lemma:parallelflip» C d E F h54).2.1
  have h56 : PR C d f E := «lemma:collinearparallel» C d F E f h55 h36 h38
  have h57 : PR C d E f := («lemma:parallelflip» C d f E h56).2.1
  have h58 : H = H := «cn:equalityreflexive» H
  have h59 : CO E H H := Or.inr (Or.inr (Or.inl h58))
  have h60 : BE G H K := h3
  have h61 : CO A b G := («lemma:collinearorder» G A b h19).2.1
  have h62 : CO E f H := («lemma:collinearorder» H E f h32).2.1
  have h63 : PR A b E f := h41
  have h64 : CO f E H := («lemma:collinearorder» E f H h62).1
  have h65 : PR A b f E := («lemma:parallelflip» A b E f h63).2.1
  have h66 : PR A b H E := «lemma:collinearparallel» A b f E H h65 h64 h34
  have h67 : PR H E A b := «lemma:parallelsymmetric» A b H E h66
  have h68 : PR E H b A := («lemma:parallelflip» H E A b h67).2.2
  have h69 : CO b A G := («lemma:collinearorder» A b G h61).1
  have h70 : PR E H G A := «lemma:collinearparallel» E H b A G h68 h69 h21
  have h71 : PR E H A G := («lemma:parallelflip» E H G A h70).2.1
  have h72 : PR A G E H := «lemma:parallelsymmetric» E H A G h71
  have h73 : PR C d E f := h57
  have h74 : PR C d f E := («lemma:parallelflip» C d E f h73).2.1
  have h75 : CO f E H := («lemma:collinearorder» E f H h62).1
  have h76 : PR C d H E := «lemma:collinearparallel» C d f E H h74 h75 h34
  have h77 : PR H E C d := «lemma:parallelsymmetric» C d H E h76
  have h78 : PR H E d C := («lemma:parallelflip» H E C d h77).2.1
  have h79 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h80 : CO d C K := («lemma:collinearorder» C K d h79).2.2.1
  have h81 : NE C K := («lemma:betweennotequal» C K d h15).2.1
  have h82 : NE K C := «lemma:inequalitysymmetric» C K h81
  have h83 : PR H E K C := «lemma:collinearparallel» H E d C K h78 h80 h82
  have h84 : PR E H C K := («lemma:parallelflip» H E K C h83).2.2
  have h85 : TP E H C K := «lemma:paralleldef2B» E H C K h84
  have h86 : SS C K E H := h85.2.2.2
  have h87 : NC E H K := («lemma:parallelNC» E H C K h84).2.2.2
  have h88 : BE K H G := «axiom:betweennesssymmetry» G H K h60
  have h89 : OS K E H G := ⟨H, h88, h59, h87⟩
  have h90 : OS C E H G := «lemma:planeseparation» C K E H G h86 h89
  obtain ⟨Q, h91⟩ := id h90
  have h92 : BE C Q G := h91.1
  have h93 : CO E H Q := h91.2.1
  have h94 : PR C d E f := h57
  have h95 : PR E f C d := «lemma:parallelsymmetric» C d E f h94
  have h96 : TP E f C d := «lemma:paralleldef2B» E f C d h95
  have h97 : SS C d E f := h96.2.2.2
  have h98 : SS d C E f := («lemma:samesidesymmetric» C d E f h97).1
  have h99 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h100 : CO H E f := («lemma:collinearorder» E H f h99).1
  have h101 : CO H E Q := («lemma:collinearorder» E H Q h93).1
  have h102 : CO E f Q := «lemma:collinear4» H E f Q h100 h101 h34
  have h103 : NC C E f := («lemma:parallelNC» C d E f h94).2.1
  have h104 : NC E f C := («lemma:NCorder» C E f h103).2.1
  have h105 : OS C E f G := ⟨Q, h92, h102, h104⟩
  have h106 : OS d E f G := «lemma:planeseparation» d C E f G h98 h105
  obtain ⟨P, h107⟩ := id h106
  have h108 : BE d P G := h107.1
  have h114 : (CR A f G H) ∨ (CR A E G H) := by
    have hf : (¬((CR A f G H) ∨ (CR A E G H))) → False := by
      intro h109
      have h110 : (¬(CR A f G H)) ∧ (¬(CR A E G H)) := ⟨fun h => h109 (Or.inl h), fun h => h109 (Or.inr (h))⟩
      have h111 : ¬(CR A f G H) := h110.1
      have h112 : ¬(CR A E G H) := h110.2
      have h113 : CR A E G H := «lemma:30helper» A b E f G H h63 h13 h14 h111
      exact h112 h113
    exact Classical.byContradiction hf
  have h120 : (CR C f K H) ∨ (CR C E K H) := by
    have hf : (¬((CR C f K H) ∨ (CR C E K H))) → False := by
      intro h115
      have h116 : (¬(CR C f K H)) ∧ (¬(CR C E K H)) := ⟨fun h => h115 (Or.inl h), fun h => h115 (Or.inr (h))⟩
      have h117 : ¬(CR C f K H) := h116.1
      have h118 : ¬(CR C E K H) := h116.2
      have h119 : CR C E K H := «lemma:30helper» C d E f K H h94 h15 h14 h117
      exact h118 h119
    exact Classical.byContradiction hf
  have h121 : CO A B G := h4
  have h122 : CO E F H := h5
  have h123 : CO F E H := («lemma:collinearorder» E F H h122).1
  have h124 : CO B A G := («lemma:collinearorder» A B G h121).1
  have h125 : PR A B F E := («lemma:parallelflip» A B E F h1).2.1
  have h126 : PR A B H E := «lemma:collinearparallel» A B F E H h125 h123 h34
  have h127 : PR A B E H := («lemma:parallelflip» A B H E h126).2.1
  have h128 : PR E H A B := «lemma:parallelsymmetric» A B E H h127
  have h129 : PR E H B A := («lemma:parallelflip» E H A B h128).2.1
  have h130 : PR E H G A := «lemma:collinearparallel» E H B A G h129 h124 h21
  have h131 : PR E H A G := («lemma:parallelflip» E H G A h130).2.1
  have h132 : PR A G E H := «lemma:parallelsymmetric» E H A G h131
  have h133 : NC A G H := («lemma:parallelNC» A G E H h132).2.2.2
  have h134 : PR C D F E := («lemma:parallelflip» C D E F h2).2.1
  have h135 : PR C D H E := «lemma:collinearparallel» C D F E H h134 h123 h34
  have h136 : PR C D E H := («lemma:parallelflip» C D H E h135).2.1
  have h137 : PR E H C D := «lemma:parallelsymmetric» C D E H h136
  have h138 : PR E H D C := («lemma:parallelflip» E H C D h137).2.1
  have h139 : CO D C K := («lemma:collinearorder» C D K h6).1
  have h140 : PR E H K C := «lemma:collinearparallel» E H D C K h138 h139 h82
  have h141 : PR E H C K := («lemma:parallelflip» E H K C h140).2.1
  have h142 : PR C K E H := «lemma:parallelsymmetric» E H C K h141
  have h143 : NC C K H := («lemma:parallelNC» C K E H h142).2.2.2
  have h144 : NC K H C := («lemma:NCorder» C K H h143).2.1
  have h145 : NC E H K := («lemma:parallelNC» E H K C h140).1
  have h146 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h147 : NE H f := («lemma:betweennotequal» E H f h14).1
  have h148 : NE f H := «lemma:inequalitysymmetric» H f h147
  have h149 : H = H := «cn:equalityreflexive» H
  have h150 : CO E H H := Or.inr (Or.inr (Or.inl h149))
  have h151 : NC f H K := «lemma:NChelper» E H K f H h145 h146 h150 h148
  have h152 : NC K H f := («lemma:NCorder» f H K h151).2.2.2.2
  have h153 : CO K H H := Or.inr (Or.inr (Or.inl h149))
  have h273 : PR A b C d := by
    rcases h114 with h155 | h209
    · have h156 : OS A G H f := («lemma:crossimpliesopposite» A f G H h155 h133).1
      have h207 : PR A b C d := by
        rcases h120 with h158 | h162
        · have h159 : OS f H K C := («lemma:crossimpliesopposite» C f K H h158 h143).2.2.2
          have h160 : PR A b C d := «proposition:30A» A b E f C d G H K h63 h94 h60 h13 h14 h15 h156 h159
          exact h160
        · obtain ⟨M, h163⟩ := id h162
          have h164 : BE C M E := h163.1
          have h165 : BE K M H := h163.2
          have h166 : CO K M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h165))))
          have h167 : CO K H M := («lemma:collinearorder» K M H h166).2.2.2.1
          have h168 : BE f H E := «axiom:betweennesssymmetry» E H f h14
          have h169 : (CO K H M) ∧ (CO K H H) ∧ (CO K H M) ∧ (BE f H E) ∧ (BE C M E) ∧ (NC K H f) ∧ (NC K H C) := ⟨h167, h153, h167, h168, h164, h152, h144⟩
          have h170 : SS f C K H := ⟨E, H, M, h153, h167, h168, h164, h152, h144⟩
          have h171 : K = K := «cn:equalityreflexive» K
          have h172 : CO K H K := Or.inr (Or.inl h171)
          have h173 : (BE C K d) ∧ (CO K H K) ∧ (NC K H C) := ⟨h15, h172, h144⟩
          have h174 : OS C K H d := ⟨K, h15, h172, h144⟩
          have h175 : OS f K H d := «lemma:planeseparation» f C K H d h170 h174
          obtain ⟨m, h176⟩ := id h175
          have h177 : BE f m d := h176.1
          have h178 : CO K H m := h176.2.1
          have h179 : PR f E C d := «lemma:parallelsymmetric» C d f E h74
          obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h180'⟩ := id h179
          have h180 : ¬(ME f E C d) := h180'.2.2.2.2.2.2.2.2.1
          have h181 : NE C d := h50
          have h182 : CO f H E := («lemma:collinearorder» E f H h62).2.1
          have h183 : CO C K d := h42
          have h184 : NE f E := («lemma:betweennotequal» f H E h168).2.2
          have h185 : NE f H := «lemma:inequalitysymmetric» H f h147
          have h186 : NE K d := («lemma:betweennotequal» C K d h15).1
          have h187 : CO H K m := («lemma:collinearorder» K H m h178).1
          have h188 : BE H m K := «lemma:collinearbetween» f H E C K d m h182 h183 h184 h181 h185 h186 h180 h177 h187
          have h189 : BE K m H := «axiom:betweennesssymmetry» H m K h188
          have h190 : BE d m f := «axiom:betweennesssymmetry» f m d h177
          have h191 : (BE d m f) ∧ (BE K m H) := ⟨h190, h189⟩
          have h192 : CR d f K H := ⟨m, h190, h189⟩
          have h193 : NC C K H := («lemma:NCorder» K H C h144).2.2.1
          have h194 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
          have h195 : NE d K := «lemma:inequalitysymmetric» K d h186
          have h196 : CO C K K := Or.inr (Or.inr (Or.inl h171))
          have h197 : NC d K H := «lemma:NChelper» C K H d K h193 h194 h196 h195
          have h198 : OS d H K f := («lemma:crossimpliesopposite» d f K H h192 h197).2.1
          have h199 : PR A b E f := h41
          have h200 : PR d C E f := («lemma:parallelflip» C d E f h94).1
          have h201 : BE d K C := «axiom:betweennesssymmetry» C K d h15
          have h202 : OS f H K d := «lemma:oppositesidesymmetric» d H K f h198
          have h203 : OS A G H f := h156
          have h204 : PR A b d C := «proposition:30A» A b E f d C G H K h199 h200 h60 h13 h14 h201 h203 h202
          have h205 : PR A b C d := («lemma:parallelflip» A b d C h204).2.1
          exact h205
      exact h207
    · have h271 : PR A b C d := by
        rcases h120 with h211 | h261
        · obtain ⟨M, h212⟩ := id h211
          have h213 : BE C M f := h212.1
          have h214 : BE K M H := h212.2
          have h215 : CO K M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h214))))
          have h216 : CO K H M := («lemma:collinearorder» K M H h215).2.2.2.1
          have h217 : BE E H f := h11.1
          have h218 : NC K H E := («lemma:NCorder» E H K h145).2.2.2.2
          have h219 : NC K H C := («lemma:NCorder» C K H h143).2.1
          have h220 : (CO K H M) ∧ (CO K H H) ∧ (CO K H M) ∧ (BE E H f) ∧ (BE C M f) ∧ (NC K H E) ∧ (NC K H C) := ⟨h216, h153, h216, h14, h213, h218, h144⟩
          have h221 : SS E C K H := ⟨f, H, M, h153, h216, h217, h213, h218, h219⟩
          have h222 : K = K := «cn:equalityreflexive» K
          have h223 : CO K H K := Or.inr (Or.inl h222)
          have h224 : (BE C K d) ∧ (CO K H K) ∧ (NC K H C) := ⟨h15, h223, h144⟩
          have h225 : OS C K H d := ⟨K, h15, h223, h219⟩
          have h226 : OS E K H d := «lemma:planeseparation» E C K H d h221 h225
          obtain ⟨m, h227⟩ := id h226
          have h228 : BE E m d := h227.1
          have h229 : CO K H m := h227.2.1
          have h230 : PR E f C d := «lemma:parallelsymmetric» C d E f h94
          obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h231'⟩ := id h230
          have h231 : ¬(ME E f C d) := h231'.2.2.2.2.2.2.2.2.1
          have h232 : NE C d := h50
          have h233 : CO E H f := («lemma:collinearorder» H E f h100).1
          have h234 : CO C K d := h42
          have h235 : NE E f := («lemma:betweennotequal» E H f h217).2.2
          have h236 : NE E H := «lemma:inequalitysymmetric» H E h34
          have h237 : NE K d := («lemma:betweennotequal» C K d h15).1
          have h238 : CO H K m := («lemma:collinearorder» K H m h229).1
          have h239 : BE H m K := «lemma:collinearbetween» E H f C K d m h233 h234 h235 h232 h236 h237 h231 h228 h238
          have h240 : BE K m H := «axiom:betweennesssymmetry» H m K h239
          have h241 : BE d m E := «axiom:betweennesssymmetry» E m d h228
          have h242 : (BE d m E) ∧ (BE K m H) := ⟨h241, h240⟩
          have h243 : CR d E K H := ⟨m, h241, h240⟩
          have h244 : NC C K H := («lemma:NCorder» K H C h219).2.2.1
          have h245 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
          have h246 : NE d K := «lemma:inequalitysymmetric» K d h237
          have h247 : CO C K K := Or.inr (Or.inr (Or.inl h222))
          have h248 : NC d K H := «lemma:NChelper» C K H d K h244 h245 h247 h246
          have h249 : OS d H K E := («lemma:crossimpliesopposite» d E K H h243 h248).2.1
          have h250 : PR d C f E := («lemma:parallelflip» C d f E h74).1
          have h251 : BE d K C := «axiom:betweennesssymmetry» C K d h15
          have h252 : OS E H K d := «lemma:oppositesidesymmetric» d H K E h249
          have h253 : OS A G H E := («lemma:crossimpliesopposite» A E G H h209 h133).1
          have h254 : PR A b f E := h40
          have h255 : PR d C f E := h250
          have h256 : BE f H E := «axiom:betweennesssymmetry» E H f h217
          have h257 : BE d K C := h251
          have h258 : PR A b d C := «proposition:30A» A b f E d C G H K h254 h255 h60 h13 h256 h257 h253 h252
          have h259 : PR A b C d := («lemma:parallelflip» A b d C h258).2.1
          exact h259
        · have h262 : OS C H K E := («lemma:crossimpliesopposite» C E K H h261 h143).2.1
          have h263 : OS E H K C := «lemma:oppositesidesymmetric» C H K E h262
          have h264 : OS A G H E := («lemma:crossimpliesopposite» A E G H h209 h133).1
          have h265 : PR A b f E := h40
          have h266 : PR C d f E := h56
          have h267 : BE C K d := h12.1
          have h268 : BE f H E := «axiom:betweennesssymmetry» E H f h14
          have h269 : PR A b C d := «proposition:30A» A b f E C d G H K h265 h266 h60 h13 h268 h267 h264 h263
          exact h269
      exact h271
  have h274 : PR A b d C := («lemma:parallelflip» A b C d h273).2.1
  have h275 : CO d C D := («lemma:collinearorder» C d D h46).1
  have h276 : NE D C := «lemma:inequalitysymmetric» C D h17
  have h277 : PR A b D C := «lemma:collinearparallel» A b d C D h274 h275 h276
  have h278 : PR A b C D := («lemma:parallelflip» A b D C h277).2.1
  have h279 : PR C D A b := «lemma:parallelsymmetric» A b C D h278
  have h280 : PR C D b A := («lemma:parallelflip» C D A b h279).2.1
  have h281 : CO b A B := («lemma:collinearorder» A b B h22).1
  have h282 : NC A B E := («lemma:parallelNC» A B E H h127).1
  have h283 : NE B A := («lemma:NCdistinct» A B E h282).2.2.2.1
  have h284 : PR C D B A := «lemma:collinearparallel» C D b A B h280 h281 h283
  have h285 : PR C D A B := («lemma:parallelflip» C D B A h284).2.1
  have h286 : PR A B C D := «lemma:parallelsymmetric» C D A B h285
  exact h286

end Euclid
