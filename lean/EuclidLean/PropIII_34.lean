import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_20D
import EuclidLean.L_III_31A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_acuteplusacute
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_anglesumNC
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_angletrichotomy2
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_doublesum
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_supplementinequality
import EuclidLean.L_supplements2
import EuclidLean.Prop10
import EuclidLean.Prop11
import EuclidLean.Prop13
import EuclidLean.Prop23
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.34» (J G P Q B K L N : 𝕄) (h1 : CI J G P Q) (h2 : ON B J) (h3 : NC K L N) :
    ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
  have h4 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h2
  have h5 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G B P Q h4 h5
  obtain ⟨b, h7⟩ := «lemma:extension» G B G B h4 h4
  have h8 : BE G B b := h7.1
  obtain ⟨r, h9⟩ := «proposition:11» G B b h8
  have h10 : NC G B r := «lemma:rightangleNC» G B r h9
  obtain ⟨X, Y, h224⟩ : ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
    have hor : (EA G B r K L N) ∨ (¬(EA G B r K L N)) := Classical.byCases (fun h : EA G B r K L N => Or.inl h) (fun h => Or.inr h)
    rcases hor with h12 | h48
    · have h13 : EA G B r K L N := h12
      have h14 : EA K L N G B r := «lemma:equalanglessymmetric» G B r K L N h13
      have h15 : RR K L N := «lemma:equaltorightisright» G B r K L N h9 h14
      have h16 : G = G := «cn:equalityreflexive» G
      have h17 : (G = G) ∨ (LT G G P Q) := Or.inl h16
      have h18 : IC G J := ⟨G, P, Q, h1, Or.inl h16⟩
      have h19 : NE B G := «lemma:inequalitysymmetric» G B h4
      obtain ⟨i, Y, h20⟩ := «postulate:line-circle» J G P Q G B h1 h18 h19
      have h21 : BE B G Y := h20.2.1
      have h22 : ON Y J := h20.2.2.2.1
      obtain ⟨t, h23⟩ := «proposition:11» B G Y h21
      have h24 : RR t G B := «lemma:8.2» B G t h23
      have h25 : NC B G t := «lemma:rightangleNC» B G t h23
      have h26 : NE G t := («lemma:NCdistinct» B G t h25).2.1
      have h27 : NE t G := «lemma:inequalitysymmetric» G t h26
      obtain ⟨j, X, h28⟩ := «postulate:line-circle» J G P Q G t h1 h18 h27
      have h29 : BE t G X := h28.2.1
      have h30 : ON X J := h28.2.2.2.1
      have h31 : CO t G X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
      have h32 : NE G X := («lemma:betweennotequal» t G X h29).1
      have h33 : NE X G := «lemma:inequalitysymmetric» G X h32
      have h34 : RR X G B := «lemma:collinearright» t G B X h24 h31 h33
      have h35 : NC X G B := «lemma:rightangleNC» X G B h34
      have h36 : NC B G X := («lemma:NCorder» X G B h35).2.2.2.2
      have h37 : B = B := «cn:equalityreflexive» B
      have h38 : CO B G B := Or.inr (Or.inl h37)
      have h39 : CO B G Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
      have h40 : NE B Y := («lemma:betweennotequal» B G Y h21).2.2
      have h41 : NC B Y X := «lemma:NChelper» B G X B Y h36 h38 h39 h40
      have h42 : NE X B := («lemma:NCdistinct» X G B h35).2.2.1
      have h43 : NE X Y := («lemma:NCdistinct» B Y X h41).2.2.2.2.1
      have h44 : RR B X Y := «lemma:III.31A» J G P Q X B Y h1 h30 h2 h22 h21 h42 h43
      have h45 : EA B X Y K L N := «lemma:Euclid4» B X Y K L N h44 h15
      have h46 : (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := ⟨h30, h22, h45⟩
      exact ⟨X, Y, h46⟩
    · obtain ⟨X, Y, h222⟩ : ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := by
        have hor : (AO K L N G B r) ∨ (¬(AO K L N G B r)) := Classical.byCases (fun h : AO K L N G B r => Or.inl h) (fun h => Or.inr h)
        rcases hor with h50 | h111
        · have h51 : AO K L N G B r := h50
          have h52 : AC K L N := ⟨G, B, r, h9, h51⟩
          obtain ⟨u, v, w, h53⟩ := «lemma:acuteplusacute» K L N K L N h52 h52
          have h54 : NC u v w := «lemma:anglesumNC» K L N K L N u v w h53
          obtain ⟨c, y, h55⟩ := «proposition:23» G B u v w h4 h54
          have h56 : RA G B y := h55.1
          have h57 : EA c G y u v w := h55.2
          have h58 : EA u v w c G y := «lemma:equalanglessymmetric» c G y u v w h57
          have h59 : NC c G y := «lemma:equalanglesNC» u v w c G y h58
          have h60 : NE c G := («lemma:NCdistinct» c G y h59).1
          have h61 : NE G c := «lemma:inequalitysymmetric» c G h60
          have h62 : RA G y B := «lemma:ray5» G B y h56
          have h63 : c = c := «cn:equalityreflexive» c
          have h64 : (BE G c c) ∨ (c = c) ∨ (BE G c c) := Or.inr (Or.inl h63)
          have h65 : RA G c c := «lemma:ray4» G c c (Or.inr (Or.inl h63)) h61
          have h66 : EA u v w c G B := «lemma:equalangleshelper» u v w c G y c B h58 h65 h62
          obtain ⟨Y, h67⟩ := «lemma:layoff» G c P Q h61 h6
          have h68 : RA G c Y := h67.1
          have h69 : EE G Y P Q := h67.2
          have h70 : ON Y J := ⟨P, Q, G, h1, h69, h6⟩
          have h71 : B = B := «cn:equalityreflexive» B
          have h72 : (BE G B B) ∨ (B = B) ∨ (BE G B B) := Or.inr (Or.inl h71)
          have h73 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl h71)) h4
          have h74 : EA u v w Y G B := «lemma:equalangleshelper» u v w c G B Y B h66 h68 h73
          have h75 : EA Y G B u v w := «lemma:equalanglessymmetric» u v w Y G B h74
          have h76 : NC Y G B := «lemma:equalanglesNC» u v w Y G B h74
          have h77 : EA Y G B B G Y := «lemma:ABCequalsCBA» Y G B h76
          have h78 : EA B G Y Y G B := «lemma:equalanglessymmetric» Y G B B G Y h77
          have h79 : EA u v w B G Y := «lemma:equalanglestransitive» u v w Y G B B G Y h74 h77
          have h80 : AS K L N K L N B G Y := «lemma:anglesumcongruence» K L N K L N u v w B G Y h53 h79
          have h81 : DA B G Y K L N := «lemma:doublesum» K L N B G Y h80
          have h82 : NC B G Y := («lemma:NCorder» Y G B h76).2.2.2.2
          have h83 : NE B Y := («lemma:NCdistinct» B G Y h82).2.2.1
          obtain ⟨m, h84⟩ := «proposition:10» B Y h83
          have h85 : BE B m Y := h84.1
          have h86 : IC m J := «proposition:III.02» J G P Q B Y m h1 h2 h70 h85
          have h87 : CO B Y B := Or.inr (Or.inl h71)
          have h88 : CO B m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h85))))
          have h89 : CO B Y m := («lemma:collinearorder» B m Y h88).2.2.2.1
          have h90 : NE B m := («lemma:betweennotequal» B m Y h85).2.1
          have h91 : NC B Y G := («lemma:NCorder» Y G B h76).2.2.1
          have h92 : NC B m G := «lemma:NChelper» B Y G B m h91 h87 h89 h90
          have h93 : NE m G := («lemma:NCdistinct» B m G h92).2.1
          have h94 : NE G m := «lemma:inequalitysymmetric» m G h93
          obtain ⟨z, h95⟩ := «lemma:extension» G m G m h94 h94
          have h96 : BE G m z := h95.1
          have h97 : NE m z := («lemma:betweennotequal» G m z h96).1
          have h98 : NE z m := «lemma:inequalitysymmetric» m z h97
          obtain ⟨i, X, h99⟩ := «postulate:line-circle» J G P Q m z h1 h86 h98
          have h100 : BE z m X := h99.2.1
          have h101 : ON X J := h99.2.2.2.1
          have h102 : BE z m G := «axiom:betweennesssymmetry» G m z h96
          have h103 : RA m G X := ⟨z, h100, h102⟩
          have h104 : SS G G B Y := «lemma:samesidereflexive» B Y G h91
          have h105 : SS G X B Y := «lemma:sameside2» G G B Y m X h104 h88 h103
          have h106 : DA B G Y B X Y := «lemma:III.20D» J G P Q X B Y h1 h101 h2 h70 h105
          have h107 : EA K L N B X Y := «lemma:anglebisectorunique» B G Y K L N B X Y h81 h106
          have h108 : EA B X Y K L N := «lemma:equalanglessymmetric» K L N B X Y h107
          have h109 : (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := ⟨h101, h70, h108⟩
          exact ⟨X, Y, h109⟩
        · have h112 : AO G B r K L N := «lemma:angletrichotomy2» G B r K L N h10 h3 h48 h111
          have h113 : NE K L := («lemma:NCdistinct» K L N h3).1
          obtain ⟨l, h114⟩ := «lemma:extension» K L K L h113 h113
          have h115 : BE K L l := h114.1
          have h116 : N = N := «cn:equalityreflexive» N
          have h117 : NE L N := («lemma:NCdistinct» K L N h3).2.1
          have h118 : (BE L N N) ∨ (N = N) ∨ (BE L N N) := Or.inr (Or.inl h116)
          have h119 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl h116)) h117
          have h120 : SU K L N N l := ⟨h119, h115⟩
          have h121 : r = r := «cn:equalityreflexive» r
          have h122 : NE B r := («lemma:NCdistinct» G B r h10).2.1
          have h123 : (BE B r r) ∨ (r = r) ∨ (BE B r r) := Or.inr (Or.inl h121)
          have h124 : RA B r r := «lemma:ray4» B r r (Or.inr (Or.inl h121)) h122
          have h125 : SU G B r r b := ⟨h124, h8⟩
          have h126 : AO N L l r B b := «lemma:supplementinequality» K L N N l G B r r b h120 h125 h112
          have h127 : CO G B b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h128 : NE B b := («lemma:betweennotequal» G B b h8).1
          have h129 : NE b B := «lemma:inequalitysymmetric» B b h128
          have h130 : RR b B r := «lemma:collinearright» G B r b h9 h127 h129
          have h131 : RR r B b := «lemma:8.2» b B r h130
          have h132 : AC N L l := ⟨r, B, b, h131, h126⟩
          obtain ⟨u, v, w, h133⟩ := «lemma:acuteplusacute» N L l N L l h132 h132
          have h134 : NC u v w := «lemma:anglesumNC» N L l N L l u v w h133
          obtain ⟨c, y, h135⟩ := «proposition:23» G B u v w h4 h134
          have h136 : RA G B y := h135.1
          have h137 : EA c G y u v w := h135.2
          have h138 : EA u v w c G y := «lemma:equalanglessymmetric» c G y u v w h137
          have h139 : NC c G y := «lemma:equalanglesNC» u v w c G y h138
          have h140 : NE c G := («lemma:NCdistinct» c G y h139).1
          have h141 : NE G c := «lemma:inequalitysymmetric» c G h140
          have h142 : RA G y B := «lemma:ray5» G B y h136
          have h143 : c = c := «cn:equalityreflexive» c
          have h144 : (BE G c c) ∨ (c = c) ∨ (BE G c c) := Or.inr (Or.inl h143)
          have h145 : RA G c c := «lemma:ray4» G c c (Or.inr (Or.inl h143)) h141
          have h146 : EA u v w c G B := «lemma:equalangleshelper» u v w c G y c B h138 h145 h142
          obtain ⟨Y, h147⟩ := «lemma:layoff» G c P Q h141 h6
          have h148 : RA G c Y := h147.1
          have h149 : EE G Y P Q := h147.2
          have h150 : ON Y J := ⟨P, Q, G, h1, h149, h6⟩
          have h151 : B = B := «cn:equalityreflexive» B
          have h152 : (BE G B B) ∨ (B = B) ∨ (BE G B B) := Or.inr (Or.inl h151)
          have h153 : RA G B B := «lemma:ray4» G B B (Or.inr (Or.inl h151)) h4
          have h154 : EA u v w Y G B := «lemma:equalangleshelper» u v w c G B Y B h146 h148 h153
          have h155 : EA Y G B u v w := «lemma:equalanglessymmetric» u v w Y G B h154
          have h156 : NC Y G B := «lemma:equalanglesNC» u v w Y G B h154
          have h157 : EA Y G B B G Y := «lemma:ABCequalsCBA» Y G B h156
          have h158 : EA B G Y Y G B := «lemma:equalanglessymmetric» Y G B B G Y h157
          have h159 : EA u v w B G Y := «lemma:equalanglestransitive» u v w Y G B B G Y h154 h157
          have h160 : AS N L l N L l B G Y := «lemma:anglesumcongruence» N L l N L l u v w B G Y h133 h159
          have h161 : DA B G Y N L l := «lemma:doublesum» N L l B G Y h160
          have h162 : NC B G Y := («lemma:NCorder» Y G B h156).2.2.2.2
          have h163 : NE B Y := («lemma:NCdistinct» B G Y h162).2.2.1
          obtain ⟨m, h164⟩ := «proposition:10» B Y h163
          have h165 : BE B m Y := h164.1
          have h166 : IC m J := «proposition:III.02» J G P Q B Y m h1 h2 h150 h165
          have h167 : CO B Y B := Or.inr (Or.inl h151)
          have h168 : CO B m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h165))))
          have h169 : CO B Y m := («lemma:collinearorder» B m Y h168).2.2.2.1
          have h170 : NE B m := («lemma:betweennotequal» B m Y h165).2.1
          have h171 : NC B Y G := («lemma:NCorder» Y G B h156).2.2.1
          have h172 : NC B m G := «lemma:NChelper» B Y G B m h171 h167 h169 h170
          have h173 : NE m G := («lemma:NCdistinct» B m G h172).2.1
          have h174 : NE G m := «lemma:inequalitysymmetric» m G h173
          obtain ⟨z, h175⟩ := «lemma:extension» G m G m h174 h174
          have h176 : BE G m z := h175.1
          have h177 : NE m z := («lemma:betweennotequal» G m z h176).1
          have h178 : NE z m := «lemma:inequalitysymmetric» m z h177
          obtain ⟨i, a, h179⟩ := «postulate:line-circle» J G P Q m z h1 h166 h178
          have h180 : BE z m a := h179.2.1
          have h181 : ON a J := h179.2.2.2.1
          have h182 : BE z m G := «axiom:betweennesssymmetry» G m z h176
          have h183 : RA m G a := ⟨z, h180, h182⟩
          have h184 : SS G G B Y := «lemma:samesidereflexive» B Y G h171
          have h185 : SS G a B Y := «lemma:sameside2» G G B Y m a h184 h168 h183
          have h186 : DA B G Y B a Y := «lemma:III.20D» J G P Q a B Y h1 h181 h2 h150 h185
          have h187 : EA N L l B a Y := «lemma:anglebisectorunique» B G Y N L l B a Y h161 h186
          have h188 : EA B a Y N L l := «lemma:equalanglessymmetric» N L l B a Y h187
          have h189 : EA N L l B a Y := «lemma:equalanglessymmetric» B a Y N L l h188
          have h190 : NC B a Y := «lemma:equalanglesNC» N L l B a Y h189
          have h191 : NC B Y a := («lemma:NCorder» B a Y h190).2.2.2.1
          have h192 : NC B m a := «lemma:NChelper» B Y a B m h191 h167 h169 h170
          have h193 : NE m a := («lemma:NCdistinct» B m a h192).2.1
          have h194 : NE a m := «lemma:inequalitysymmetric» m a h193
          obtain ⟨k, X, h195⟩ := «postulate:line-circle» J G P Q m a h1 h166 h194
          have h196 : BE a m X := h195.2.1
          have h197 : ON X J := h195.2.2.2.1
          have h198 : CR B Y a X := ⟨m, h165, h196⟩
          have h199 : NE B a := («lemma:NCdistinct» B a Y h190).1
          have h200 : NE a Y := («lemma:NCdistinct» B a Y h190).2.1
          have h201 : RT B a Y B X Y := «proposition:III.22» J G P Q B a Y X h1 h2 h181 h150 h197 h198 h199 h200
          have h202 : CO K L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h115))))
          have h203 : CO L K l := («lemma:collinearorder» K L l h202).1
          have h204 : L = L := «cn:equalityreflexive» L
          have h205 : CO L K L := Or.inr (Or.inl h204)
          have h206 : NE L l := («lemma:betweennotequal» K L l h115).1
          have h207 : NE l L := «lemma:inequalitysymmetric» L l h206
          have h208 : NC L K N := («lemma:NCorder» K L N h3).1
          have h209 : NC l L N := «lemma:NChelper» L K N l L h208 h203 h205 h207
          have h210 : NC N L l := («lemma:NCorder» l L N h209).2.2.2.2
          have h211 : RT l L N N L K := «proposition:13» K L l N h115 h210
          have h212 : EA l L N N L l := «lemma:ABCequalsCBA» l L N h209
          have h213 : RT N L l N L K := «lemma:RTcongruence» l L N N L K N L l h211 h212
          have h214 : RT N L K N L l := «lemma:RTsymmetric» N L l N L K h213
          have h215 : NC N L K := («lemma:NCorder» L K N h208).2.2.1
          have h216 : EA N L K K L N := «lemma:ABCequalsCBA» N L K h215
          have h217 : RT K L N N L l := «lemma:RTcongruence» N L K N L l K L N h214 h216
          have h218 : RT N L l K L N := «lemma:RTsymmetric» K L N N L l h217
          have h219 : EA B X Y K L N := («lemma:supplements2» B a Y B X Y N L l K L N h201 h188 h218).1
          have h220 : (ON X J) ∧ (ON Y J) ∧ (EA B X Y K L N) := ⟨h197, h150, h219⟩
          exact ⟨X, Y, h220⟩
      exact ⟨X, Y, h222⟩
  exact ⟨X, Y, h224⟩

end Euclid
