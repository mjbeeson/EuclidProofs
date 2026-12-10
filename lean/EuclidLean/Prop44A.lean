import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_PGrotate
import EuclidLean.L_Playfair
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_collinearparallel2
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelbetween
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidetransitive
import EuclidLean.L_triangletoparallelogram
import EuclidLean.Prop15
import EuclidLean.Prop30
import EuclidLean.Prop31
import EuclidLean.Prop33B
import EuclidLean.Prop34
import EuclidLean.Prop43
import EuclidLean.Prop43B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:44A» (B E F G J D N A : 𝕄) (h1 : PG B E F G) (h2 : EA E B G J D N) (h3 : BE A B E) :
    ∃ X Y, (PG A B X Y) ∧ (EA A B X J D N) ∧ (EF B E F G Y X B A) ∧ (BE G B X) := by
  have h4 : PG E F G B := «lemma:PGrotate» B E F G h1
  have h5 : PG F G B E := «lemma:PGrotate» E F G B h4
  have h6 : PG G B E F := «lemma:PGrotate» F G B E h5
  have h7 : PR G F B E := h6.2
  have h8 : NC G B E := («lemma:parallelNC» G F B E h7).2.1
  have h9 : NE G B := («lemma:NCdistinct» G B E h8).1
  obtain ⟨q, h10⟩ := «lemma:extension» G B G B h9 h9
  have h11 : BE G B q := h10.1
  have h12 : EE B q G B := h10.2
  have h13 : NC E B G := («lemma:NCorder» G B E h8).2.2.2.2
  have h14 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h15 : CO E B A := («lemma:collinearorder» A B E h14).2.2.2.2
  have h16 : B = B := «cn:equalityreflexive» B
  have h17 : CO E B B := Or.inr (Or.inr (Or.inl h16))
  have h18 : NE A B := («lemma:betweennotequal» A B E h3).2.1
  have h19 : NC A B G := «lemma:NChelper» E B G A B h13 h15 h17 h18
  have h20 : CO G B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h21 : NC G B A := («lemma:NCorder» A B G h19).2.2.2.2
  have h22 : NE G q := («lemma:betweennotequal» G B q h11).2.2
  have h23 : NE q G := «lemma:inequalitysymmetric» G q h22
  have h24 : G = G := «cn:equalityreflexive» G
  have h25 : CO G B G := Or.inr (Or.inl h24)
  have h26 : NC q G A := «lemma:NChelper» G B A q G h21 h20 h25 h23
  have h27 : NC G q A := («lemma:NCorder» q G A h26).1
  obtain ⟨H, h, T, h28⟩ := «proposition:31» G B q A h11 h27
  have h29 : BE H A h := h28.1
  have h30 : PR H h G q := h28.2.2.2.2.2.2.2.1
  have h31 : BE H T q := h28.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h32 : BE A T B := h28.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h33 : EE H A B q := h28.2.2.2.2.2.2.2.2.1
  have h34 : PR H h q G := («lemma:parallelflip» H h G q h30).2.1
  have h35 : CO G B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h36 : CO q G B := («lemma:collinearorder» G B q h35).2.2.1
  have h37 : NE B G := («lemma:NCdistinct» A B G h19).2.1
  have h38 : PR H h B G := «lemma:collinearparallel» H h q G B h34 h36 h37
  have h39 : PR H h G B := («lemma:parallelflip» H h B G h38).2.1
  have h40 : PR G B H h := «lemma:parallelsymmetric» H h G B h39
  have h41 : PR G B h H := («lemma:parallelflip» G B H h h40).2.1
  have h42 : CO H A h := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h43 : CO h H A := («lemma:collinearorder» H A h h42).2.2.1
  have h44 : NE H A := («lemma:betweennotequal» H A h h29).2.1
  have h45 : NE A H := «lemma:inequalitysymmetric» H A h44
  have h46 : PR G B A H := «lemma:collinearparallel» G B h H A h41 h43 h45
  have h47 : PR G B H A := («lemma:parallelflip» G B A H h46).2.1
  have h48 : PR H A G B := «lemma:parallelsymmetric» G B H A h47
  have h49 : EE H A G B := «lemma:congruencetransitive» H A B q G B h33 h12
  have h50 : B = B := «cn:equalityreflexive» B
  have h51 : CO A B B := Or.inr (Or.inr (Or.inl h50))
  have h52 : CO A T B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
  have h53 : CO A B T := («lemma:collinearorder» A T B h52).2.2.2.1
  have h54 : NC B H A := («lemma:parallelNC» G B H A h47).2.2.1
  have h55 : NC A B H := («lemma:NCorder» B H A h54).2.2.1
  have h56 : NC H A B := («lemma:parallelNC» H A G B h48).2.2.2
  have h57 : NC A B H := («lemma:NCorder» H A B h56).2.1
  have h58 : (CO A B T) ∧ (CO A B B) ∧ (BE H T q) ∧ (BE G B q) ∧ (NC A B H) ∧ (NC A B G) := ⟨h53, h51, h31, h11, h55, h19⟩
  have h59 : SS H G A B := ⟨q, T, B, h53, h51, h31, h11, h57, h19⟩
  have h60 : (PR H G A B) ∧ (EE H G A B) := «proposition:33B» H A G B h48 h49 h59
  have h61 : PR H G A B := h60.1
  have h62 : PR A B H G := «lemma:parallelsymmetric» H G A B h61
  have h63 : PR A B G H := («lemma:parallelflip» A B H G h62).2.1
  have h64 : PG G B E F := h6
  have h65 : (PR G B E F) ∧ (PR G F B E) := h64
  have h66 : PR G B E F := h65.1
  have h67 : PR G F B E := h7
  have h68 : PR G F E B := («lemma:parallelflip» G F B E h67).2.1
  have h69 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h70 : CO E B A := («lemma:collinearorder» A B E h69).2.2.2.2
  have h71 : PR G F A B := «lemma:collinearparallel» G F E B A h68 h70 h18
  have h72 : PR A B G F := «lemma:parallelsymmetric» G F A B h71
  have h73 : CO G H F := «lemma:Playfair» A B G H F h63 h72
  have h74 : PR H A B G := («lemma:parallelflip» H A G B h48).2.1
  have h75 : PR G B F E := («lemma:parallelflip» G B E F h66).2.1
  have h76 : PR F E G B := «lemma:parallelsymmetric» G B F E h75
  have h77 : PG H A B G := ⟨h74, h61⟩
  obtain ⟨j, h78⟩ := «lemma:diagonalsmeet» H A B G h77
  have h79 : BE H j B := h78.1
  have h80 : BE A j G := h78.2
  have h81 : PG G B E F := h6
  obtain ⟨k, h82⟩ := «lemma:diagonalsmeet» G B E F h81
  have h83 : BE G k E := h82.1
  have h84 : BE B k F := h82.2
  have h85 : PR H A G B := h48
  have h86 : PR F E G B := h76
  have h87 : BE E B A := «axiom:betweennesssymmetry» A B E h3
  have h88 : E = E := «cn:equalityreflexive» E
  have h89 : B = B := «cn:equalityreflexive» B
  have h90 : A = A := «cn:equalityreflexive» A
  have h91 : CO F E E := Or.inr (Or.inr (Or.inl h88))
  have h92 : CO G B B := Or.inr (Or.inr (Or.inl h89))
  have h93 : CO H A A := Or.inr (Or.inr (Or.inl h90))
  have h94 : NC F E B := («lemma:parallelNC» G F E B h68).2.2.1
  have h95 : NE F E := («lemma:NCdistinct» F E B h94).1
  have h96 : NE G B := («lemma:NCdistinct» G B A h21).1
  have h97 : NC H A G := («lemma:parallelNC» H A G B h85).1
  have h98 : NE H A := («lemma:NCdistinct» H A G h97).1
  have h99 : PR H A F E := «proposition:30» H A G B F E A B E h85 h86 h3 h93 h92 h91 h98 h96 h95
  have h100 : EE H A G B := h49
  have h101 : EE G B F E := («proposition:34» G B E F h81).2.1
  have h102 : EE H A F E := «lemma:congruencetransitive» H A G B F E h100 h101
  have h103 : PG H A B G := h77
  have h104 : PG G B E F := h6
  have h105 : PR G F B E := h104.2
  have h106 : PR H G A B := h103.2
  have h107 : PR B E G F := «lemma:parallelsymmetric» G F B E h105
  have h108 : PR A B H G := «lemma:parallelsymmetric» H G A B h106
  have h109 : TP B E G F := «lemma:paralleldef2B» B E G F h107
  have h110 : TP A B H G := «lemma:paralleldef2B» A B H G h108
  have h111 : SS G F B E := h109.2.2.2
  have h112 : SS H G A B := h110.2.2.2
  have h113 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h114 : NE A E := («lemma:betweennotequal» A B E h3).2.2
  have h115 : SS H G A E := «lemma:samesidecollinear» H G A B E h112 h113 h114
  have h116 : SS G F E B := «lemma:samesideflip» G F B E h111
  have h117 : CO E B A := («lemma:collinearorder» A B E h113).2.2.2.2
  have h118 : NE E A := «lemma:inequalitysymmetric» A E h114
  have h119 : SS G F E A := «lemma:samesidecollinear» G F E B A h116 h117 h118
  have h120 : SS G F A E := «lemma:samesideflip» G F E A h119
  have h121 : SS H F A E := «lemma:samesidetransitive» H G A E F h115 h120
  have h122 : (PR H A F E) ∧ (EE H A F E) ∧ (SS H F A E) := ⟨h99, h102, h121⟩
  have h123 : PR H F A E := («proposition:33B» H A F E h99 h102 h121).1
  have h124 : PR H A E F := («lemma:parallelflip» H A F E h99).2.1
  have h125 : PG H A E F := ⟨h124, h123⟩
  have h126 : NC H F E := («lemma:parallelNC» H A F E h99).2.1
  have h127 : NC E F H := («lemma:NCorder» H F E h126).2.2.2.2
  obtain ⟨t, h128⟩ := «lemma:diagonalsbisect» H A E F h125
  have h129 : MI H t E := h128.1
  have h130 : MI A t F := h128.2
  have h131 : (BE H t E) ∧ (EE H t t E) := h129
  have h132 : EE H t t E := h131.2
  have h133 : (BE A t F) ∧ (EE A t t F) := h130
  have h134 : EE A t t F := h133.2
  have h135 : EE A t F t := («lemma:congruenceflip» A t t F h134).2.2
  have h136 : BE A t F := h133.1
  have h137 : BE H t E := h131.1
  have h138 : BE A B E := h3
  have h139 : EE H t E t := («lemma:congruenceflip» H t t E h132).2.2
  have h140 : EE t A t F := («lemma:congruenceflip» A t F t h135).1
  have h141 : NC H E F := («lemma:NCorder» E F H h127).2.2.1
  obtain ⟨K, h142⟩ := «postulate:Euclid5» A t F H E B h136 h137 h138 h139 h140 h141
  have h143 : BE F E K := h142.2
  have h144 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h143))))
  have h145 : CO E F K := («lemma:collinearorder» F E K h144).1
  have h146 : NE F K := («lemma:betweennotequal» F E K h143).2.2
  have h147 : NE K F := «lemma:inequalitysymmetric» F K h146
  have h148 : PR H A K F := «lemma:collinearparallel» H A E F K h124 h145 h147
  have h149 : PR H A F K := («lemma:parallelflip» H A K F h148).2.1
  have h150 : PR F K H A := «lemma:parallelsymmetric» H A F K h149
  have h151 : PR F K A H := («lemma:parallelflip» F K H A h150).2.1
  have h152 : H = H := «cn:equalityreflexive» H
  have h153 : CO A H H := Or.inr (Or.inr (Or.inl h152))
  obtain ⟨L, h154⟩ := «lemma:triangletoparallelogram» F K A H H h151 h153
  have h155 : PG H L K F := h154.1
  have h156 : CO A H L := h154.2
  have h157 : PR H L K F := h155.1
  have h158 : NC L K F := («lemma:parallelNC» H L K F h157).2.2.1
  have h159 : NE L K := («lemma:NCdistinct» L K F h158).1
  have h160 : NE K L := «lemma:inequalitysymmetric» L K h159
  have h161 : PG G B E F := h6
  have h162 : PR G B E F := h161.1
  have h163 : PR G B F E := («lemma:parallelflip» G B E F h162).2.1
  have h164 : CO F E E := Or.inr (Or.inr (Or.inl h88))
  have h165 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h143))))
  have h166 : NE E K := («lemma:betweennotequal» F E K h143).1
  have h167 : PR G B E K := «lemma:collinearparallel2» G B F E E K h163 h164 h165 h166
  have h168 : PR E K G B := «lemma:parallelsymmetric» G B E K h167
  have h169 : CO G B B := Or.inr (Or.inr (Or.inl h89))
  obtain ⟨M, h170⟩ := «lemma:triangletoparallelogram» E K G B B h168 h169
  have h172 : PG H L K F := h154.1
  have h173 : PG L K F H := «lemma:PGrotate» H L K F h172
  have h174 : PG K L H F := «lemma:PGflip» L K F H h173
  have h175 : PG L H F K := «lemma:PGrotate» K L H F h174
  have h176 : PG H F K L := «lemma:PGrotate» L H F K h175
  have h177 : BE F E K := h142.2
  have h178 : BE A B E := h3
  have h179 : PG H A B G := h77
  have h180 : PG A H G B := «lemma:PGflip» H A B G h179
  have h181 : PR A H G B := h180.1
  have h182 : K = K := «cn:equalityreflexive» K
  have h183 : E = E := «cn:equalityreflexive» E
  have h184 : F = F := «cn:equalityreflexive» F
  have h185 : BE H B K := h142.1
  have h186 : PG B M K E := h170.1
  have h187 : PR B E M K := h186.2
  have h188 : PR M K B E := «lemma:parallelsymmetric» B E M K h187
  have h189 : PR K M E B := («lemma:parallelflip» M K B E h188).2.2
  have h190 : PG G B E F := h6
  have h191 : PR G F B E := h190.2
  have h192 : NC E M K := («lemma:parallelNC» B E M K h187).2.2.1
  have h193 : NC B E K := («lemma:parallelNC» G B E K h167).2.2.1
  have h194 : NC G F B := («lemma:parallelNC» G F B E h191).1
  have h195 : PR M K B E := («lemma:parallelflip» K M E B h189).2.2
  have h196 : PR G F B E := («lemma:parallelflip» G F E B h68).2.1
  have h197 : BE K E F := «axiom:betweennesssymmetry» F E K h177
  have h198 : CO M K K := Or.inr (Or.inr (Or.inl h182))
  have h199 : CO B E E := Or.inr (Or.inr (Or.inl h183))
  have h200 : CO G F F := Or.inr (Or.inr (Or.inl h184))
  have h201 : NE M K := («lemma:NCdistinct» E M K h192).2.1
  have h202 : NE B E := («lemma:NCdistinct» B E K h193).1
  have h203 : NE G F := («lemma:NCdistinct» G F B h194).1
  have h204 : PR M K G F := «proposition:30» M K B E G F K E F h195 h196 h197 h198 h199 h200 h201 h202 h203
  have h205 : PR K M F G := («lemma:parallelflip» M K G F h204).2.2
  have h206 : PR F G K M := «lemma:parallelsymmetric» K M F G h205
  have h207 : PG H L K F := h154.1
  have h208 : PR H F L K := h207.2
  have h209 : PR L K H F := «lemma:parallelsymmetric» H F L K h208
  have h210 : PR K L H F := («lemma:parallelflip» L K H F h209).1
  have h211 : CO H F G := («lemma:collinearorder» G H F h73).2.1
  have h212 : PR K L G F := «lemma:collinearparallel» K L H F G h210 h211 h203
  have h213 : PR K L F G := («lemma:parallelflip» K L G F h212).2.1
  have h214 : PR F G K L := «lemma:parallelsymmetric» K L F G h213
  have h215 : CO K M L := «lemma:Playfair» F G K M L h206 h214
  have h216 : CO M K L := («lemma:collinearorder» K M L h215).1
  have h217 : PR B E M K := h186.2
  have h218 : NE L K := «lemma:inequalitysymmetric» K L h160
  have h219 : PR B E L K := «lemma:collinearparallel» B E M K L h217 h216 h218
  have h220 : PR L K B E := «lemma:parallelsymmetric» B E L K h219
  have h221 : PR L K E B := («lemma:parallelflip» L K B E h220).2.1
  have h222 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h178))))
  have h223 : CO E B A := («lemma:collinearorder» A B E h222).2.2.2.2
  have h224 : PR L K A B := «lemma:collinearparallel» L K E B A h221 h223 h18
  have h225 : PR A B L K := «lemma:parallelsymmetric» L K A B h224
  have h226 : PR A B K L := («lemma:parallelflip» A B L K h225).2.1
  have h227 : BE K B H := «axiom:betweennesssymmetry» H B K h185
  have h228 : CO L A H := («lemma:collinearorder» A H L h156).2.2.1
  have h229 : BE L A H := «lemma:parallelbetween» K B H A L h227 h226 h228
  have h230 : BE H A L := «axiom:betweennesssymmetry» L A H h229
  have h231 : PR H A G B := («lemma:parallelflip» A H G B h181).1
  have h232 : CO G B M := h170.2
  have h233 : NC B M K := («lemma:parallelNC» B E M K h217).2.1
  have h234 : NE M B := («lemma:NCdistinct» B M K h233).2.2.2.1
  have h235 : PR H A M B := «lemma:collinearparallel» H A G B M h231 h232 h234
  have h236 : PR M B H A := «lemma:parallelsymmetric» H A M B h235
  have h237 : PR M B A H := («lemma:parallelflip» M B H A h236).2.1
  have h238 : CO A H L := («lemma:collinearorder» L A H h228).2.1
  have h239 : PG H L K F := h154.1
  have h240 : PR H L K F := h239.1
  have h241 : NC H L K := («lemma:parallelNC» H L K F h240).1
  have h242 : NE L H := («lemma:NCdistinct» H L K h241).2.2.2.1
  have h243 : PR M B L H := «lemma:collinearparallel» M B A H L h237 h238 h242
  have h244 : PR M B H L := («lemma:parallelflip» M B L H h243).2.1
  have h245 : CO L M K := («lemma:collinearorder» M K L h216).2.2.1
  have h246 : BE L M K := «lemma:parallelbetween» H B K M L h185 h244 h245
  have h247 : PG G B E F := h6
  have h248 : PR G B E F := h247.1
  have h249 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h177))))
  have h250 : CO E F K := («lemma:collinearorder» F E K h249).1
  have h251 : NE F K := («lemma:betweennotequal» F E K h177).2.2
  have h252 : NE K F := «lemma:inequalitysymmetric» F K h251
  have h253 : PR G B K F := «lemma:collinearparallel» G B E F K h248 h250 h252
  have h254 : CO F G H := («lemma:collinearorder» H F G h211).2.1
  have h255 : BE F G H := «lemma:parallelbetween» K B H G F h227 h253 h254
  have h256 : BE H G F := «axiom:betweennesssymmetry» F G H h255
  have h257 : PG H A B G := h77
  have h258 : PG A B G H := «lemma:PGrotate» H A B G h257
  have h259 : PG B G H A := «lemma:PGrotate» A B G H h258
  have h260 : PG G H A B := «lemma:PGrotate» B G H A h259
  have h261 : PG M K E B := «lemma:PGrotate» B M K E h186
  have h262 : PG K E B M := «lemma:PGrotate» M K E B h261
  have h263 : PG E B M K := «lemma:PGrotate» K E B M h262
  have h264 : EF B E F G L M B A := «proposition:43» H F K L A G M E B h176 h230 h256 h246 h177 h185 h260 h263
  have h265 : PG H L K F := h154.1
  have h266 : BE H G F := h256
  have h267 : BE H A L := h230
  have h268 : BE L M K := h246
  have h269 : PG A H G B := «lemma:PGflip» H A B G h257
  have h270 : PG M B E K := «lemma:PGflip» B M K E h186
  have h271 : PG A B M L := «proposition:43B» H L K F G A E M B h265 h266 h267 h177 h268 h269 h270
  have h272 : EA E B G J D N := h2
  have h273 : BE A B E := h3
  have h274 : CO H G F := («lemma:collinearorder» G H F h73).1
  have h275 : CO L M K := h245
  have h276 : NE H F := («lemma:betweennotequal» H G F h266).2.2
  have h277 : NE L K := («lemma:betweennotequal» L M K h268).2.2
  have h278 : NE H G := («lemma:betweennotequal» H G F h266).2.1
  have h279 : NE M K := («lemma:betweennotequal» L M K h268).1
  have h280 : PR H F L K := h265.2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h281'⟩ := id h280
  have h281 : ¬(ME H F L K) := h281'.2.2.2.2.2.2.2.2.1
  have h282 : BE H B K := h142.1
  have h283 : CO G M B := («lemma:collinearorder» G B M h232).2.2.2.1
  have h284 : BE G B M := «lemma:collinearbetween» H G F L M K B h274 h275 h276 h277 h278 h279 h281 h282 h283
  have h285 : EA A B M G B E := («proposition:15» G B M A E h284 h273 h21).2
  have h286 : EA G B E E B G := «lemma:ABCequalsCBA» G B E h8
  have h287 : EA A B M E B G := «lemma:equalanglestransitive» A B M G B E E B G h285 h286
  have h288 : EA A B M J D N := «lemma:equalanglestransitive» A B M E B G J D N h287 h272
  have h289 : (PG A B M L) ∧ (EA A B M J D N) ∧ (EF B E F G L M B A) ∧ (BE G B M) := ⟨h271, h288, h264, h284⟩
  exact ⟨M, L, h289⟩

end Euclid
