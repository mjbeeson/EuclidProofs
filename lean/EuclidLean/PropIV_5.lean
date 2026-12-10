import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_9_5
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_EuclidOriginal
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_acuteplusacute
import EuclidLean.L_acuteplusright
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_anglesofrightareacute
import EuclidLean.L_anglesumswap
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_halfangleisacute
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_rightangleNC
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop09
import EuclidLean.Prop10
import EuclidLean.Prop11B
import EuclidLean.Prop15

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.5» (A B C : 𝕄) (h1 : NC A B C) :
    ∃ X J, (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (EE X A X B) ∧ (EE X A X C) := by
  have h2 : NC B A C := («lemma:NCorder» A B C h1).1
  have h3 : NE A B := («lemma:NCdistinct» A B C h1).1
  have h4 : NE A C := («lemma:NCdistinct» B A C h2).2.1
  obtain ⟨Q, h5⟩ := «proposition:09» B A C h2
  have h6 : EA B A Q Q A C := h5.1
  have h7 : IA B A C Q := h5.2
  obtain ⟨U, V, h8⟩ := id h7
  have h9 : RA A B U := h8.1
  have h10 : RA A C V := h8.2.1
  have h11 : BE U Q V := h8.2.2
  have h12 : NC Q A C := «lemma:equalanglesNC» B A Q Q A C h6
  have h13 : EA Q A C B A Q := «lemma:equalanglessymmetric» B A Q Q A C h6
  have h14 : NC B A Q := «lemma:equalanglesNC» Q A C B A Q h13
  have h15 : NE A Q := («lemma:NCdistinct» B A Q h14).2.1
  have h16 : EA B A Q B A Q := «lemma:equalanglesreflexive» B A Q h14
  have h17 : EA Q A C Q A C := «lemma:equalanglesreflexive» Q A C h12
  have h18 : Q = Q := «cn:equalityreflexive» Q
  have h19 : (BE A Q Q) ∨ (Q = Q) ∨ (BE A Q Q) := Or.inr (Or.inl h18)
  have h20 : RA A Q Q := «lemma:ray4» A Q Q (Or.inr (Or.inl h18)) h15
  have h21 : EA B A Q U A Q := «lemma:equalangleshelper» B A Q B A Q U Q h16 h9 h20
  have h22 : EA Q A C Q A V := «lemma:equalangleshelper» Q A C Q A C Q V h17 h20 h10
  have h23 : AS B A Q Q A C U A V := ⟨Q, h21, h22, h11⟩
  have h24 : AC B A Q := «lemma:halfangleisacute» B A Q Q A C U A V h23 h6
  obtain ⟨K, L, M, h25⟩ := id h24
  have h26 : RR K L M := h25.1
  have h27 : AO B A Q K L M := h25.2
  have h28 : EA Q A C C A Q := «lemma:ABCequalsCBA» Q A C h12
  have h29 : EA B A Q C A Q := «lemma:equalanglestransitive» B A Q Q A C C A Q h6 h28
  have h30 : EA C A Q B A Q := «lemma:equalanglessymmetric» B A Q C A Q h29
  obtain ⟨D, h31⟩ := «proposition:10» A B h3
  have h32 : BE A D B := h31.1
  have h33 : EE D A D B := h31.2
  obtain ⟨E, h34⟩ := «proposition:10» A C h4
  have h35 : BE A E C := h34.1
  have h36 : EE E A E C := h34.2
  have h37 : RA A B D := «lemma:ray4» A D B (Or.inl h32) h3
  have h38 : RA A C E := «lemma:ray4» A E C (Or.inl h35) h4
  have h39 : EA B A Q D A Q := «lemma:equalangleshelper» B A Q B A Q D Q h16 h37 h20
  have h40 : EA D A Q B A Q := «lemma:equalanglessymmetric» B A Q D A Q h39
  have h41 : AO D A Q K L M := «lemma:angleorderrespectscongruence2» B A Q K L M D A Q h27 h40
  have h42 : AC D A Q := ⟨K, L, M, h26, h41⟩
  have h43 : NC C A Q := («lemma:NCorder» Q A C h12).2.2.2.2
  have h44 : EA C A Q C A Q := «lemma:equalanglesreflexive» C A Q h43
  have h45 : EA C A Q E A Q := «lemma:equalangleshelper» C A Q C A Q E Q h44 h38 h20
  have h46 : EA E A Q C A Q := «lemma:equalanglessymmetric» C A Q E A Q h45
  have h47 : EA E A Q B A Q := «lemma:equalanglestransitive» E A Q C A Q B A Q h46 h30
  have h48 : AO E A Q K L M := «lemma:angleorderrespectscongruence2» B A Q K L M E A Q h27 h47
  have h49 : AC E A Q := ⟨K, L, M, h26, h48⟩
  have h50 : NE Q A := «lemma:inequalitysymmetric» A Q h15
  obtain ⟨q, h51⟩ := «lemma:extension» Q A Q A h50 h50
  have h52 : BE Q A q := h51.1
  have h53 : CO Q A q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h52))))
  have h54 : CO A Q q := («lemma:collinearorder» Q A q h53).1
  have h55 : NE A q := («lemma:betweennotequal» Q A q h52).1
  have h56 : NC A B Q := («lemma:NCorder» B A Q h14).1
  have h57 : NC A Q B := («lemma:NCorder» B A Q h14).2.1
  have h58 : A = A := «cn:equalityreflexive» A
  have h59 : CO A Q A := Or.inr (Or.inl h58)
  have h60 : NC A q B := «lemma:NChelper» A Q B A q h57 h59 h54 h55
  have h61 : NC B A q := («lemma:NCorder» A q B h60).2.2.1
  have h62 : NC A Q C := («lemma:NCorder» Q A C h12).1
  have h63 : NC A q C := «lemma:NChelper» A Q C A q h62 h59 h54 h55
  have h64 : NC C A q := («lemma:NCorder» A q C h63).2.2.1
  have h65 : BE q A Q := «axiom:betweennesssymmetry» Q A q h52
  have h66 : BE B D A := «axiom:betweennesssymmetry» A D B h32
  obtain ⟨P, h67⟩ := «proposition:11B» B D A q h66 h61
  have h68 : RR B D P := h67.1
  have h69 : OS P B A q := h67.2
  obtain ⟨S, h70⟩ := id h69
  have h71 : BE P S q := h70.1
  have h72 : CO B A S := h70.2.1
  have h73 : NC B A P := h70.2.2
  have h74 : CO B A A := Or.inr (Or.inr (Or.inl h58))
  have h75 : SS P Q B A := ⟨q, S, A, h72, h74, h71, h52, h73, h14⟩
  have h76 : SS P Q A B := «lemma:samesideflip» P Q B A h75
  have h77 : CO A B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h32)))))
  have h78 : NE A D := («lemma:betweennotequal» A D B h32).2.1
  have h79 : SS P Q A D := «lemma:samesidecollinear» P Q A B D h76 h77 h78
  have h80 : SS P Q D A := «lemma:samesideflip» P Q A D h79
  have h81 : SS Q P D A := («lemma:samesidesymmetric» P Q D A h80).1
  have h82 : NC B D P := «lemma:rightangleNC» B D P h68
  have h83 : NE D P := («lemma:NCdistinct» B D P h82).2.1
  have h84 : NE P D := «lemma:inequalitysymmetric» D P h83
  obtain ⟨p, h85⟩ := «lemma:extension» P D P D h84 h84
  have h86 : BE P D p := h85.1
  have h87 : D = D := «cn:equalityreflexive» D
  have h88 : CO B D D := Or.inr (Or.inr (Or.inl h87))
  have h89 : CO B D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h66))))
  have h90 : NE D A := «lemma:inequalitysymmetric» A D h78
  have h91 : NC D A P := «lemma:NChelper» B D P D A h82 h88 h89 h90
  have h92 : CO D A D := Or.inr (Or.inl h87)
  have h93 : OS P D A p := ⟨D, h86, h92, h91⟩
  have h94 : OS Q D A p := «lemma:planeseparation» Q P D A p h81 h93
  have h95 : OS p D A Q := «lemma:oppositesidesymmetric» Q D A p h94
  have h96 : BE p D P := «axiom:betweennesssymmetry» P D p h86
  have h97 : RR A D P := «lemma:collinearright» B D P A h68 h89 h78
  have h98 : RR P D A := «lemma:8.2» A D P h97
  obtain ⟨k, l, m, h99⟩ := «lemma:acuteplusright» D A Q P D A h42 h98
  have h100 : AS P D A D A Q k l m := «lemma:anglesumswap» D A Q P D A k l m h99
  obtain ⟨G, h101⟩ := «lemma:EuclidOriginal» p D P q A Q k l m h96 h65 h95 h100
  have h102 : BE p D G := h101.1
  have h103 : BE q A G := h101.2
  have h104 : RA D P G := ⟨p, h102, h96⟩
  have h105 : RR A D G := «lemma:8.3» A D P G h97 h104
  have h106 : RA A Q G := ⟨q, h103, h65⟩
  have h107 : BE C E A := «axiom:betweennesssymmetry» A E C h35
  obtain ⟨R, h108⟩ := «proposition:11B» C E A q h107 h64
  have h109 : RR C E R := h108.1
  have h110 : OS R C A q := h108.2
  obtain ⟨N, h111⟩ := id h110
  have h112 : BE R N q := h111.1
  have h113 : CO C A N := h111.2.1
  have h114 : NC C A R := h111.2.2
  have h115 : CO C A A := Or.inr (Or.inr (Or.inl h58))
  have h116 : SS R Q C A := ⟨q, N, A, h113, h115, h112, h52, h114, h43⟩
  have h117 : SS R Q A C := «lemma:samesideflip» R Q C A h116
  have h118 : CO A C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h35)))))
  have h119 : NE A E := («lemma:betweennotequal» A E C h35).2.1
  have h120 : SS R Q A E := «lemma:samesidecollinear» R Q A C E h117 h118 h119
  have h121 : SS R Q E A := «lemma:samesideflip» R Q A E h120
  have h122 : SS Q R E A := («lemma:samesidesymmetric» R Q E A h121).1
  have h123 : NC C E R := «lemma:rightangleNC» C E R h109
  have h124 : NE E R := («lemma:NCdistinct» C E R h123).2.1
  have h125 : NE R E := «lemma:inequalitysymmetric» E R h124
  obtain ⟨r, h126⟩ := «lemma:extension» R E R E h125 h125
  have h127 : BE R E r := h126.1
  have h128 : E = E := «cn:equalityreflexive» E
  have h129 : CO C E E := Or.inr (Or.inr (Or.inl h128))
  have h130 : CO C E A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h107))))
  have h131 : NE E A := «lemma:inequalitysymmetric» A E h119
  have h132 : NC E A R := «lemma:NChelper» C E R E A h123 h129 h130 h131
  have h133 : CO E A E := Or.inr (Or.inl h128)
  have h134 : OS R E A r := ⟨E, h127, h133, h132⟩
  have h135 : OS Q E A r := «lemma:planeseparation» Q R E A r h122 h134
  have h136 : OS r E A Q := «lemma:oppositesidesymmetric» Q E A r h135
  have h137 : BE r E R := «axiom:betweennesssymmetry» R E r h127
  have h138 : RR A E R := «lemma:collinearright» C E R A h109 h130 h119
  have h139 : RR R E A := «lemma:8.2» A E R h138
  obtain ⟨n, o, s, h140⟩ := «lemma:acuteplusright» E A Q R E A h49 h139
  have h141 : AS R E A E A Q n o s := «lemma:anglesumswap» E A Q R E A n o s h140
  obtain ⟨H, h142⟩ := «lemma:EuclidOriginal» r E R q A Q n o s h137 h65 h136 h141
  have h143 : BE r E H := h142.1
  have h144 : BE q A H := h142.2
  have h145 : RA E R H := ⟨r, h143, h137⟩
  have h146 : RR A E H := «lemma:8.3» A E R H h138 h145
  have h147 : RA A Q H := ⟨q, h144, h65⟩
  have h148 : RA A G H := «lemma:ray3» A Q G H h106 h147
  have h149 : (BE A H G) ∨ (G = H) ∨ (BE A G H) := «lemma:ray1» A G H h148
  have h150 : (AC D A G) ∧ (AC D G A) ∧ (AC G A D) ∧ (AC A G D) := «lemma:anglesofrightareacute» A D G h105
  have h151 : AC A G D := h150.2.2.2
  have h152 : (AC E A H) ∧ (AC E H A) ∧ (AC H A E) ∧ (AC A H E) := «lemma:anglesofrightareacute» A E H h146
  have h153 : AC A H E := h152.2.2.2
  have h154 : NC A D G := «lemma:rightangleNC» A D G h105
  have h155 : NC A G D := («lemma:NCorder» A D G h154).2.2.2.1
  have h156 : NE D G := («lemma:NCdistinct» A D G h154).2.1
  have h157 : NC A E H := «lemma:rightangleNC» A E H h146
  have h158 : NC A H E := («lemma:NCorder» A E H h157).2.2.2.1
  have h159 : NE E H := («lemma:NCdistinct» A E H h157).2.1
  have h160 : CO A Q G := «lemma:rayimpliescollinear» A Q G h106
  have h161 : CO A Q H := «lemma:rayimpliescollinear» A Q H h147
  have h162 : NE A G := («lemma:betweennotequal» q A G h103).1
  have h163 : NE A H := («lemma:betweennotequal» q A H h144).1
  have h164 : RA A D U := «lemma:ray3» A B D U h37 h9
  have h165 : NE A U := «lemma:raystrict» A D U h164
  have h166 : CO A B U := «lemma:rayimpliescollinear» A B U h9
  have h167 : CO A B A := Or.inr (Or.inl h58)
  have h168 : NC A U Q := «lemma:NChelper» A B Q A U h56 h167 h166 h165
  have h169 : NC A Q U := («lemma:NCorder» A U Q h168).2.2.2.1
  have h170 : CO A Q Q := Or.inr (Or.inr (Or.inl h18))
  have h171 : OS U A Q V := ⟨Q, h11, h170, h169⟩
  have h172 : OS D A Q V := «lemma:9.5» U A Q V A D h171 h164 h59
  have h173 : OS V A Q D := «lemma:oppositesidesymmetric» D A Q V h172
  have h174 : RA A E V := «lemma:ray3» A C E V h38 h10
  have h175 : OS E A Q D := «lemma:9.5» V A Q D A E h173 h174 h59
  have h176 : OS D A Q E := «lemma:oppositesidesymmetric» E A Q D h175
  obtain ⟨T, h177⟩ := id h176
  have h178 : BE D T E := h177.1
  have h179 : CO A Q T := h177.2.1
  have h180 : NC A Q D := h177.2.2
  have h181 : NC A C Q := («lemma:NCorder» C A Q h43).1
  have h182 : CO A C A := Or.inr (Or.inl h58)
  have h183 : NC A E Q := «lemma:NChelper» A C Q A E h181 h182 h118 h119
  have h184 : NC A Q E := («lemma:NCorder» A E Q h183).2.2.2.1
  have h286 : ME D G E H := by
    rcases h149 with h186 | h234 | h241
    · have h187 : NE H G := («lemma:betweennotequal» A H G h186).1
      have h188 : NE G H := «lemma:inequalitysymmetric» H G h187
      have h189 : CO G H T := «lemma:collinear5» A Q G H T h15 h160 h161 h179
      have h190 : CO H G T := («lemma:collinearorder» G H T h189).1
      have h191 : NC H G E := «lemma:NChelper» A Q E H G h184 h161 h160 h187
      have h192 : BE E T D := «axiom:betweennesssymmetry» D T E h178
      have h193 : OS E H G D := ⟨T, h192, h190, h191⟩
      obtain ⟨O, h194⟩ := «lemma:extension» E H E H h159 h159
      have h195 : BE E H O := h194.1
      have h196 : (EA A H E O H G) ∧ (EA E H G A H O) := «proposition:15» A H G E O h186 h195 h158
      have h197 : EA A H E O H G := h196.1
      have h198 : EA O H G A H E := «lemma:equalanglessymmetric» A H E O H G h197
      obtain ⟨t, u, v, h199⟩ := id h153
      have h200 : RR t u v := h199.1
      have h201 : AO A H E t u v := h199.2
      have h202 : AO O H G t u v := «lemma:angleorderrespectscongruence2» A H E t u v O H G h201 h198
      have h203 : AC O H G := ⟨t, u, v, h200, h202⟩
      have h204 : BE G H A := «axiom:betweennesssymmetry» A H G h186
      have h205 : NE G A := «lemma:inequalitysymmetric» A G h162
      have h206 : RA G A H := «lemma:ray4» G H A (Or.inl h204) h205
      have h207 : D = D := «cn:equalityreflexive» D
      have h208 : NE G D := «lemma:inequalitysymmetric» D G h156
      have h209 : (BE G D D) ∨ (D = D) ∨ (BE G D D) := Or.inr (Or.inl h87)
      have h210 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl h207)) h208
      have h211 : EA A G D A G D := «lemma:equalanglesreflexive» A G D h155
      have h212 : EA A G D H G D := «lemma:equalangleshelper» A G D A G D H D h211 h206 h210
      have h213 : EA H G D A G D := «lemma:equalanglessymmetric» A G D H G D h212
      obtain ⟨w, x, z, h214⟩ := id h151
      have h215 : RR w x z := h214.1
      have h216 : AO A G D w x z := h214.2
      have h217 : AO H G D w x z := «lemma:angleorderrespectscongruence2» A G D w x z H G D h216 h213
      have h218 : AC H G D := ⟨w, x, z, h215, h217⟩
      obtain ⟨i, j, y, h219⟩ := «lemma:acuteplusacute» O H G H G D h203 h218
      obtain ⟨I, h220⟩ := «lemma:extension» D G D G h156 h156
      have h221 : BE D G I := h220.1
      have h222 : BE I G D := «axiom:betweennesssymmetry» D G I h221
      obtain ⟨F, h223⟩ := «lemma:EuclidOriginal» E H O I G D i j y h195 h222 h193 h219
      have h224 : BE E H F := h223.1
      have h225 : BE I G F := h223.2
      have h226 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h224))))
      have h227 : CO I G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h222))))
      have h228 : CO I G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h225))))
      have h229 : NE I G := («lemma:betweennotequal» I G F h225).2.1
      have h230 : CO G D F := «lemma:collinear4» I G D F h227 h228 h229
      have h231 : CO D G F := («lemma:collinearorder» G D F h230).1
      have h232 : ME D G E H := ⟨F, h156, h159, h231, h226⟩
      exact h232
    · have h235 : G = G := «cn:equalityreflexive» G
      have h236 : CO D G G := Or.inr (Or.inr (Or.inl h235))
      have h237 : H = G := «lemma:equalitysymmetric» G H h234
      have h238 : CO E H G := Or.inr (Or.inr (Or.inl h237))
      have h239 : ME D G E H := ⟨G, h156, h159, h236, h238⟩
      exact h239
    · have h242 : NE G H := («lemma:betweennotequal» A G H h241).1
      have h243 : CO G H T := «lemma:collinear5» A Q G H T h15 h160 h161 h179
      have h244 : NC G H D := «lemma:NChelper» A Q D G H h180 h160 h161 h242
      have h245 : OS D G H E := ⟨T, h178, h243, h244⟩
      obtain ⟨I, h246⟩ := «lemma:extension» D G D G h156 h156
      have h247 : BE D G I := h246.1
      have h248 : (EA A G D I G H) ∧ (EA D G H A G I) := «proposition:15» A G H D I h241 h247 h155
      have h249 : EA A G D I G H := h248.1
      have h250 : EA I G H A G D := «lemma:equalanglessymmetric» A G D I G H h249
      obtain ⟨t, u, v, h251⟩ := id h151
      have h252 : RR t u v := h251.1
      have h253 : AO A G D t u v := h251.2
      have h254 : AO I G H t u v := «lemma:angleorderrespectscongruence2» A G D t u v I G H h253 h250
      have h255 : AC I G H := ⟨t, u, v, h252, h254⟩
      have h256 : BE H G A := «axiom:betweennesssymmetry» A G H h241
      have h257 : NE H A := «lemma:inequalitysymmetric» A H h163
      have h258 : RA H A G := «lemma:ray4» H G A (Or.inl h256) h257
      have h259 : E = E := «cn:equalityreflexive» E
      have h260 : NE H E := «lemma:inequalitysymmetric» E H h159
      have h261 : (BE H E E) ∨ (E = E) ∨ (BE H E E) := Or.inr (Or.inl h128)
      have h262 : RA H E E := «lemma:ray4» H E E (Or.inr (Or.inl h259)) h260
      have h263 : EA A H E A H E := «lemma:equalanglesreflexive» A H E h158
      have h264 : EA A H E G H E := «lemma:equalangleshelper» A H E A H E G E h263 h258 h262
      have h265 : EA G H E A H E := «lemma:equalanglessymmetric» A H E G H E h264
      obtain ⟨w, x, z, h266⟩ := id h153
      have h267 : RR w x z := h266.1
      have h268 : AO A H E w x z := h266.2
      have h269 : AO G H E w x z := «lemma:angleorderrespectscongruence2» A H E w x z G H E h268 h265
      have h270 : AC G H E := ⟨w, x, z, h267, h269⟩
      obtain ⟨i, j, y, h271⟩ := «lemma:acuteplusacute» I G H G H E h255 h270
      obtain ⟨O, h272⟩ := «lemma:extension» E H E H h159 h159
      have h273 : BE E H O := h272.1
      have h274 : BE O H E := «axiom:betweennesssymmetry» E H O h273
      obtain ⟨F, h275⟩ := «lemma:EuclidOriginal» D G I O H E i j y h247 h274 h245 h271
      have h276 : BE D G F := h275.1
      have h277 : BE O H F := h275.2
      have h278 : CO D G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h276))))
      have h279 : CO O H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h274))))
      have h280 : CO O H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h277))))
      have h281 : NE O H := («lemma:betweennotequal» O H F h277).2.1
      have h282 : CO H E F := «lemma:collinear4» O H E F h279 h280 h281
      have h283 : CO E H F := («lemma:collinearorder» H E F h282).1
      have h284 : ME D G E H := ⟨F, h156, h159, h278, h283⟩
      exact h284
  obtain ⟨X, h287⟩ := id h286
  have h288 : CO D G X := h287.2.2.1
  have h289 : CO E H X := h287.2.2.2
  have h290 : CO G D X := («lemma:collinearorder» D G X h288).1
  have h291 : CO H E X := («lemma:collinearorder» E H X h289).1
  have h311 : EE X A X B := by
    have hor : (X = D) ∨ (NE X D) := Classical.byCases (fun h : X = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h293 | h296
    · have h294 : EE X A X B := by subst h293; exact h33
      exact h294
    · have h297 : RR G D A := «lemma:8.2» A D G h105
      have h298 : RR X D A := «lemma:collinearright» G D A X h297 h290 h296
      have h299 : RR A D X := «lemma:8.2» X D A h298
      obtain ⟨W, h300⟩ := id h299
      have h301 : BE A D W := h300.1
      have h302 : EE A D W D := h300.2.1
      have h303 : EE A X W X := h300.2.2.1
      have h304 : EE D A D W := («lemma:congruenceflip» A D W D h302).1
      have h305 : EE D W D B := «cn:congruencetransitive» D A D W D B h304 h33
      have h306 : W = B := «lemma:extensionunique» A D W B h301 h32 h305
      have h307 : B = W := «lemma:equalitysymmetric» W B h306
      have h308 : EE A X B X := by subst h306; exact h303
      have h309 : EE X A X B := («lemma:congruenceflip» A X B X h308).1
      exact h309
  have h331 : EE X A X C := by
    have hor : (X = E) ∨ (NE X E) := Classical.byCases (fun h : X = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h313 | h316
    · have h314 : EE X A X C := by subst h313; exact h36
      exact h314
    · have h317 : RR H E A := «lemma:8.2» A E H h146
      have h318 : RR X E A := «lemma:collinearright» H E A X h317 h291 h316
      have h319 : RR A E X := «lemma:8.2» X E A h318
      obtain ⟨Y, h320⟩ := id h319
      have h321 : BE A E Y := h320.1
      have h322 : EE A E Y E := h320.2.1
      have h323 : EE A X Y X := h320.2.2.1
      have h324 : EE E A E Y := («lemma:congruenceflip» A E Y E h322).1
      have h325 : EE E Y E C := «cn:congruencetransitive» E A E Y E C h324 h36
      have h326 : Y = C := «lemma:extensionunique» A E Y C h321 h35 h325
      have h327 : C = Y := «lemma:equalitysymmetric» Y C h326
      have h328 : EE A X C X := by subst h326; exact h323
      have h329 : EE X A X C := («lemma:congruenceflip» A X C X h328).1
      exact h329
  have h338 : NE X A := by
    intro h332
    have h333 : A = X := «lemma:equalitysymmetric» X A h332
    have h334 : EE X B X A := «lemma:congruencesymmetric» X A X B h311
    have h335 : EE A B A A := by subst h332; exact h334
    have h336 : NE A A := «axiom:nocollapse» A B A A h3 h335
    have h337 : A = A := «cn:equalityreflexive» A
    exact h336 h337
  obtain ⟨J, h339⟩ := «postulate:Euclid3» X A h338
  have h340 : EE X B X A := «lemma:congruencesymmetric» X A X B h311
  have h341 : EE X C X A := «lemma:congruencesymmetric» X A X C h331
  have h342 : ON B J := ⟨X, A, X, h339, h340, h338⟩
  have h343 : ON C J := ⟨X, A, X, h339, h341, h338⟩
  have h344 : (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (EE X A X B) ∧ (EE X A X C) := ⟨h339, h342, h343, h311, h331⟩
  exact ⟨X, J, h344⟩

end Euclid
