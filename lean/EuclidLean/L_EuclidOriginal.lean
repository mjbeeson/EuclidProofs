import EuclidLean.Basic
import EuclidLean.L_3_6c
import EuclidLean.L_3_7b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGhelper
import EuclidLean.L_RTsymmetric
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_anglesumswap
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_equaltriangle
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray1
import EuclidLean.L_ray2
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop29
import EuclidLean.Prop31short
import EuclidLean.Prop33

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:EuclidOriginal» (A E B C F D U V W : 𝕄) (h1 : BE A E B) (h2 : BE C F D) (h3 : OS A E F D) (h4 : AS B E F E F D U V W) :
    ∃ X, (BE A E X) ∧ (BE C F X) := by
  obtain ⟨G, h5⟩ := id h3
  have h6 : BE A G D := h5.1
  have h7 : CO E F G := h5.2.1
  have h8 : NC E F A := h5.2.2
  have h9 : OS D E F A := «lemma:oppositesidesymmetric» A E F D h3
  obtain ⟨H, h10⟩ := id h9
  have h11 : BE D H A := h10.1
  have h12 : CO E F H := h10.2.1
  have h13 : NC E F D := h10.2.2
  have h19 : NC C D E := by
    have hf : (CO C D E) → False := by
      intro h14
      have h15 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
      have h16 : NE C D := («lemma:betweennotequal» C F D h2).2.2
      have h17 : CO D E F := «lemma:collinear4» C D E F h14 h15 h16
      have h18 : NC D E F := («lemma:NCorder» E F D h13).2.2.1
      exact nc_co_false h18 h17
    exact nc_of_not_co hf
  obtain ⟨P, Q, J, h20⟩ := «proposition:31short» C F D E h2 h19
  have h21 : BE P E Q := h20.1
  have h22 : EA P E F E F D := h20.2.1
  have h23 : PR P Q C D := h20.2.2.1
  have h24 : BE P J D := h20.2.2.2.1
  have h25 : BE E J F := h20.2.2.2.2
  have h26 : NE E F := («lemma:NCdistinct» E F D h13).1
  have h27 : NE F E := «lemma:inequalitysymmetric» E F h26
  obtain ⟨L, h28⟩ := «lemma:extension» F E E F h27 h26
  have h29 : BE F E L := h28.1
  have h30 : EE E L E F := h28.2
  have h31 : BE L E F := «axiom:betweennesssymmetry» F E L h29
  have h53 : NC E F P := by
    have hf : (CO E F P) → False := by
      intro h32
      have h33 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
      have h34 : NE P E := («lemma:betweennotequal» P E Q h21).2.1
      have h35 : NE E P := «lemma:inequalitysymmetric» P E h34
      have h36 : CO E P F := («lemma:collinearorder» E F P h32).2.2.2.1
      have h37 : CO E P Q := («lemma:collinearorder» P E Q h33).1
      have h38 : E = E := «cn:equalityreflexive» E
      have h39 : CO E P E := Or.inr (Or.inl h38)
      have h40 : CO F Q E := «lemma:collinear5» E P F Q E h35 h36 h37 h39
      have h41 : CO Q E F := («lemma:collinearorder» F Q E h40).2.1
      have h42 : CO Q E P := («lemma:collinearorder» E P Q h37).2.2.1
      have h43 : Q = Q := «cn:equalityreflexive» Q
      have h44 : CO Q E Q := Or.inr (Or.inl h43)
      have h45 : NE E Q := («lemma:betweennotequal» P E Q h21).1
      have h46 : NE Q E := «lemma:inequalitysymmetric» E Q h45
      have h47 : CO F P Q := «lemma:collinear5» Q E F P Q h46 h41 h42 h44
      have h48 : CO P Q F := («lemma:collinearorder» F P Q h47).2.1
      have h49 : NE F D := («lemma:betweennotequal» C F D h2).1
      have h50 : CO C D F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
      have h51 : PR P Q F D := «lemma:collinearparallel» P Q C D F h23 h50 h49
      have h52 : NC P Q F := («lemma:parallelNC» P Q F D h51).1
      exact nc_co_false h52 h48
    exact nc_of_not_co hf
  have h54 : CO E F J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h25)))))
  have h55 : OS P E F D := ⟨J, h24, h54, h53⟩
  have h56 : (EA P E F E F D) ∧ (EA L E Q E F D) ∧ (RT Q E F E F D) := «proposition:29» P Q C D E F L h23 h21 h2 h31 h55
  have h57 : EA P E F E F D := h20.2.1
  have h58 : EA L E Q E F D := h56.2.1
  have h59 : RT Q E F E F D := h56.2.2
  have h60 : AS E F D B E F U V W := «lemma:anglesumswap» B E F E F D U V W h4
  have h61 : RT E F D Q E F := «lemma:RTsymmetric» Q E F E F D h59
  have h62 : AO B E F Q E F := «lemma:fivehelper» E F D B E F U V W Q E F h60 h61
  have h73 : NC Q E F := by
    have hf : (CO Q E F) → False := by
      intro h63
      have h64 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
      have h65 : NE E Q := («lemma:betweennotequal» P E Q h21).1
      have h66 : NE Q E := «lemma:inequalitysymmetric» E Q h65
      have h67 : CO E Q F := («lemma:collinearorder» Q E F h63).1
      have h68 : CO E Q P := («lemma:collinearorder» P E Q h64).2.1
      have h69 : E = E := «cn:equalityreflexive» E
      have h70 : CO E Q E := Or.inr (Or.inl h69)
      have h71 : CO F P E := «lemma:collinear5» E Q F P E h65 h67 h68 h70
      have h72 : CO E F P := («lemma:collinearorder» F P E h71).2.2.1
      exact nc_co_false h53 h72
    exact nc_of_not_co hf
  have h74 : NC F E Q := («lemma:NCorder» Q E F h73).2.2.2.2
  have h75 : EA F E Q Q E F := «lemma:ABCequalsCBA» F E Q h74
  have h76 : AO B E F F E Q := «lemma:angleorderrespectscongruence» B E F Q E F F E Q h62 h75
  obtain ⟨M, N, I, h77⟩ := id h76
  have h78 : BE M N I := h77.1
  have h79 : RA E F M := h77.2.1
  have h80 : RA E Q I := h77.2.2.1
  have h81 : EA B E F F E N := h77.2.2.2
  have h82 : NE E M := «lemma:raystrict» E F M h79
  have h83 : NE E I := «lemma:raystrict» E Q I h80
  have h84 : RA E M F := «lemma:ray5» E F M h79
  have h85 : RA E I Q := «lemma:ray5» E Q I h80
  have h86 : CO E F M := «lemma:rayimpliescollinear» E F M h79
  have h87 : CO E Q I := «lemma:rayimpliescollinear» E Q I h80
  have h101 : NC M E I := by
    have hf : (CO M E I) → False := by
      intro h88
      have h89 : CO E M I := («lemma:collinearorder» M E I h88).1
      have h90 : CO E M F := («lemma:collinearorder» E F M h86).2.2.2.1
      have h91 : E = E := «cn:equalityreflexive» E
      have h92 : CO E M E := Or.inr (Or.inl h91)
      have h93 : CO I F E := «lemma:collinear5» E M I F E h82 h89 h90 h92
      have h94 : CO E F I := («lemma:collinearorder» I F E h93).2.2.2.2
      have h95 : CO E I Q := («lemma:collinearorder» E Q I h87).2.2.2.1
      have h96 : CO E I F := («lemma:collinearorder» I F E h93).2.2.1
      have h97 : CO E I E := Or.inr (Or.inl h91)
      have h98 : CO Q F E := «lemma:collinear5» E I Q F E h83 h95 h96 h97
      have h99 : CO E F Q := («lemma:collinearorder» Q F E h98).2.2.2.2
      have h100 : CO F E Q := («lemma:collinearorder» E F Q h99).1
      exact nc_co_false h74 h100
    exact nc_of_not_co hf
  have h102 : TR M E I := h101
  obtain ⟨a, h103⟩ := «lemma:crossbar» M E I N F Q h102 h78 h84 h85
  have h104 : RA E N a := h103.1
  have h105 : BE F a Q := h103.2
  have h106 : NE F D := («lemma:betweennotequal» C F D h2).1
  have h107 : NE D F := «lemma:inequalitysymmetric» F D h106
  have h108 : NE E Q := («lemma:betweennotequal» P E Q h21).1
  obtain ⟨S, h109⟩ := «lemma:extension» D F E Q h107 h108
  have h110 : BE D F S := h109.1
  have h111 : EE F S E Q := h109.2
  have h112 : NE C F := («lemma:betweennotequal» C F D h2).2.1
  have h113 : NE C D := («lemma:betweennotequal» C F D h2).2.2
  have h114 : NE D S := («lemma:betweennotequal» D F S h110).2.2
  have h115 : NE S D := «lemma:inequalitysymmetric» D S h114
  have h116 : BE D F C := «axiom:betweennesssymmetry» C F D h2
  have h117 : CO D F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
  have h118 : CO D F S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h110))))
  have h119 : D = D := «cn:equalityreflexive» D
  have h120 : CO D F D := Or.inr (Or.inl h119)
  have h121 : CO C S D := «lemma:collinear5» D F C S D h107 h117 h118 h120
  have h122 : CO C D S := («lemma:collinearorder» C S D h121).2.2.2.1
  have h123 : PR P Q S D := «lemma:collinearparallel» P Q C D S h23 h122 h115
  have h124 : PR P Q D S := («lemma:parallelflip» P Q S D h123).2.1
  have h125 : CO D F S := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h110))))
  have h126 : CO D S F := («lemma:collinearorder» D F S h125).2.2.2.1
  have h127 : NE F S := («lemma:betweennotequal» D F S h110).1
  have h128 : PR P Q F S := «lemma:collinearparallel» P Q D S F h124 h126 h127
  have h129 : PR P Q S F := («lemma:parallelflip» P Q F S h128).2.1
  have h130 : PR S F P Q := «lemma:parallelsymmetric» P Q S F h129
  have h131 : CO P Q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h21)))))
  have h132 : PR S F E Q := «lemma:collinearparallel» S F P Q E h130 h131 h108
  have h133 : PR E Q S F := «lemma:parallelsymmetric» S F E Q h132
  have h134 : BE D J P := «axiom:betweennesssymmetry» P J D h24
  have h135 : BE Q E P := «axiom:betweennesssymmetry» P E Q h21
  have h136 : E = E := «cn:equalityreflexive» E
  have h137 : CO E F E := Or.inr (Or.inl h136)
  have h138 : NC E F Q := («lemma:NCorder» F E Q h74).1
  have h139 : SS D Q E F := ⟨P, J, E, h54, h137, h134, h135, h13, h138⟩
  have h140 : BE S F D := «axiom:betweennesssymmetry» D F S h110
  have h141 : NC F D E := («lemma:NCorder» E F D h13).2.1
  have h142 : CO F D S := («lemma:collinearorder» D F S h125).1
  have h143 : F = F := «cn:equalityreflexive» F
  have h144 : CO F D F := Or.inr (Or.inl h143)
  have h145 : NC F S E := «lemma:NChelper» F D E F S h141 h144 h142 h127
  have h146 : NC E F S := («lemma:NCorder» F S E h145).2.2.1
  have h147 : CO E F F := Or.inr (Or.inr (Or.inl h143))
  have h148 : OS S E F D := ⟨F, h140, h147, h146⟩
  have h149 : SS Q D E F := («lemma:samesidesymmetric» D Q E F h139).1
  have h150 : OS D E F S := «lemma:oppositesidesymmetric» S E F D h148
  have h151 : OS Q E F S := «lemma:planeseparation» Q D E F S h149 h150
  have h152 : OS S E F Q := «lemma:oppositesidesymmetric» Q E F S h151
  obtain ⟨Y, h153⟩ := «lemma:PGhelper» E Q S F h133 h152
  have h154 : BE E Y F := h153.1
  have h155 : BE S Y Q := h153.2
  have h156 : BE F Y E := «axiom:betweennesssymmetry» E Y F h154
  have h157 : EE S F E Q := («lemma:congruenceflip» F S E Q h111).2.1
  have h158 : (PR S E F Q) ∧ (EE S E F Q) := «proposition:33» S F E Q Y h132 h157 h155 h156
  have h159 : PR S E F Q := h158.1
  have h160 : EE S E F Q := h158.2
  have h161 : PR S F Q E := («lemma:parallelflip» S F E Q h132).2.1
  have h162 : PG S F Q E := ⟨h161, h159⟩
  obtain ⟨Z, h163⟩ := «lemma:diagonalsbisect» S F Q E h162
  have h164 : MI S Z Q := h163.1
  have h165 : MI F Z E := h163.2
  have h166 : (BE S Z Q) ∧ (EE S Z Z Q) := h164
  have h167 : BE S Z Q := h166.1
  have h168 : EE S Z Z Q := h166.2
  have h169 : (BE F Z E) ∧ (EE F Z Z E) := h165
  have h170 : BE F Z E := h169.1
  have h171 : EE F Z Z E := h169.2
  have h172 : BE Q Z S := «axiom:betweennesssymmetry» S Z Q h167
  have h173 : BE E Z F := «axiom:betweennesssymmetry» F Z E h170
  have h174 : BE Q a F := «axiom:betweennesssymmetry» F a Q h105
  have h175 : EE Z S Z Q := («lemma:congruenceflip» S Z Z Q h168).2.1
  have h176 : EE Z Q Z S := «lemma:congruencesymmetric» Z S Z Q h175
  have h177 : EE F Z E Z := («lemma:congruenceflip» F Z Z E h171).2.2
  have h178 : EE E Z F Z := «lemma:congruencesymmetric» F Z E Z h177
  obtain ⟨X, h179⟩ := «postulate:Euclid5» Q Z S E F a h172 h173 h174 h178 h176 h146
  have h180 : BE E a X := h179.1
  have h181 : BE S F X := h179.2
  have h182 : (BE E a N) ∨ (N = a) ∨ (BE E N a) := «lemma:ray1» E N a h104
  have h183 : SS Q Q E F := «lemma:samesidereflexive» E F Q h138
  have h184 : CO E E F := Or.inl h136
  have h185 : SS Q I E F := «lemma:sameside2» Q Q E F E I h183 h184 h80
  have h192 : NC E F I := by
    have hf : (CO E F I) → False := by
      intro h186
      have h187 : CO E I Q := («lemma:collinearorder» E Q I h87).2.2.2.1
      have h188 : CO E I F := («lemma:collinearorder» E F I h186).2.2.2.1
      have h189 : CO E I E := Or.inr (Or.inl h136)
      have h190 : CO F E Q := «lemma:collinear5» E I F E Q h83 h188 h189 h187
      have h191 : CO E F Q := («lemma:collinearorder» F E Q h190).1
      exact nc_co_false h138 h191
    exact nc_of_not_co hf
  have h193 : SS I I E F := «lemma:samesidereflexive» E F I h192
  have h194 : CO E M F := («lemma:collinearorder» E F M h86).2.2.2.1
  have h195 : NE M I := («lemma:betweennotequal» M N I h78).2.2
  have h196 : RA M I N := «lemma:ray4» M N I (Or.inl h78) h195
  have h197 : SS I N E F := «lemma:sameside2» I I E F M N h193 h194 h196
  have h198 : SS N I E F := («lemma:samesidesymmetric» I N E F h197).1
  have h199 : SS I Q E F := («lemma:samesidesymmetric» Q I E F h185).1
  have h200 : SS N Q E F := «lemma:samesidetransitive» N I E F Q h198 h199
  have h201 : OS A E F B := ⟨E, h1, h137, h8⟩
  have h210 : NC E F B := by
    have hf : (CO E F B) → False := by
      intro h202
      have h203 : CO E B F := («lemma:collinearorder» E F B h202).2.2.2.1
      have h204 : NE E B := («lemma:betweennotequal» A E B h1).1
      have h205 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h206 : CO E B A := («lemma:collinearorder» A E B h205).2.1
      have h207 : CO E B E := Or.inr (Or.inl h136)
      have h208 : CO F E A := «lemma:collinear5» E B F E A h204 h203 h207 h206
      have h209 : CO E F A := («lemma:collinearorder» F E A h208).1
      exact nc_co_false h8 h209
    exact nc_of_not_co hf
  have h211 : BE B E A := «axiom:betweennesssymmetry» A E B h1
  have h212 : SS B D E F := ⟨A, E, H, h137, h12, h211, h11, h210, h13⟩
  have h213 : SS B Q E F := «lemma:samesidetransitive» B D E F Q h212 h139
  have h214 : SS Q N E F := («lemma:samesidesymmetric» N Q E F h200).1
  have h215 : SS B N E F := «lemma:samesidetransitive» B Q E F N h213 h214
  have h216 : NE E N := «lemma:ray2» E N a h104
  have h217 : NE E B := («lemma:betweennotequal» A E B h1).1
  obtain ⟨K, h218⟩ := «lemma:layoff» E N E B h216 h217
  have h219 : RA E N K := h218.1
  have h220 : EE E K E B := h218.2
  have h221 : EE E B E K := «lemma:congruencesymmetric» E K E B h220
  have h222 : SS B K E F := «lemma:sameside2» B N E F E K h215 h184 h219
  obtain ⟨d, b, c, h223⟩ := id h222
  have h224 : NC E F K := h223.2.2.2.2.2
  have h225 : NC E K F := («lemma:NCorder» E F K h224).2.2.2.1
  have h226 : NC F E K := («lemma:NCorder» E F K h224).1
  have h227 : TR E K F := h225
  have h228 : NC E B F := («lemma:NCorder» E F B h210).2.2.2.1
  have h229 : TR E B F := h228
  have h230 : F = F := «cn:equalityreflexive» F
  have h231 : (BE E F F) ∨ (F = F) ∨ (BE E F F) := Or.inr (Or.inl h143)
  have h232 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h230)) h26
  have h233 : EA B E F F E K := «lemma:equalangleshelper» B E F F E N F K h81 h232 h219
  have h234 : EA F E K K E F := «lemma:ABCequalsCBA» F E K h226
  have h235 : EA B E F K E F := «lemma:equalanglestransitive» B E F F E K K E F h233 h234
  have h236 : B = K := «lemma:equaltriangle» E B F K h229 h227 h222 h235 h221
  have h237 : RA E N B := by subst h236; exact h219
  have h238 : RA E B a := «lemma:ray3» E N B a h237 h104
  have h239 : (BE E a B) ∨ (B = a) ∨ (BE E B a) := «lemma:ray1» E B a h238
  have h254 : BE A E X := by
    rcases h239 with h241 | h245 | h250
    · have h242 : BE A E a := «lemma:3.6c» A E B a h1 h241
      have h243 : BE A E X := «lemma:3.7b» A E a X h242 h180
      exact h243
    · have h246 : a = B := «lemma:equalitysymmetric» B a h245
      have h247 : BE A E a := by subst h245; exact h1
      have h248 : BE A E X := «lemma:3.7b» A E a X h247 h180
      exact h248
    · have h251 : BE A E a := «lemma:3.7b» A E B a h1 h250
      have h252 : BE A E X := «lemma:3.7b» A E a X h251 h180
      exact h252
  have h255 : RA F D X := ⟨S, h181, h140⟩
  have h256 : (BE F X D) ∨ (D = X) ∨ (BE F D X) := «lemma:ray1» F D X h255
  have h268 : BE C F X := by
    rcases h256 with h258 | h261 | h265
    · have h259 : BE C F X := «lemma:3.6c» C F D X h2 h258
      exact h259
    · have h262 : X = D := «lemma:equalitysymmetric» D X h261
      have h263 : BE C F X := by subst h261; exact h2
      exact h263
    · have h266 : BE C F X := «lemma:3.7b» C F D X h2 h265
      exact h266
  have h270 : (BE A E X) ∧ (BE C F X) := ⟨h254, h268⟩
  exact ⟨X, h270⟩

end Euclid
