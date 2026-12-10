import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_squareparallelogram
import EuclidLean.Prop04
import EuclidLean.Prop06
import EuclidLean.Prop08
import EuclidLean.Prop10
import EuclidLean.Prop26B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.8» (A B C D : 𝕄) (h1 : SQ A B C D) :
    ∃ J M E F G H, (CI J M M E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C D J G) ∧ (TA D A J H) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G D) ∧ (BE D H A) := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h3 : EE A B C D := h2.1
  have h4 : EE A B B C := h2.2.1
  have h5 : EE A B D A := h2.2.2.1
  have h6 : RR D A B := h2.2.2.2.1
  have h7 : RR A B C := h2.2.2.2.2.1
  have h8 : RR B C D := h2.2.2.2.2.2.1
  have h9 : RR C D A := h2.2.2.2.2.2.2
  have h10 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h11⟩ := «lemma:diagonalsbisect» A B C D h10
  have h12 : MI A M C := h11.1
  have h13 : MI B M D := h11.2
  have h14 : (BE A M C) ∧ (EE A M M C) := h12
  have h15 : BE A M C := h14.1
  have h16 : EE A M M C := h14.2
  have h17 : (BE B M D) ∧ (EE B M M D) := h13
  have h18 : BE B M D := h17.1
  have h19 : EE B M M D := h17.2
  have h20 : NC A B C := «lemma:rightangleNC» A B C h7
  have h21 : NC B C D := «lemma:rightangleNC» B C D h8
  have h22 : NC C D A := «lemma:rightangleNC» C D A h9
  have h23 : NC D A B := «lemma:rightangleNC» D A B h6
  have h24 : EE B A A B := «cn:equalityreverse» B A
  have h25 : EE B C A B := «lemma:congruencesymmetric» A B B C h4
  have h26 : EE B C D A := «lemma:congruencetransitive» B C A B D A h25 h5
  have h27 : EE B C A D := («lemma:congruenceflip» B C D A h26).2.2
  have h28 : RR B A D := «lemma:8.2» D A B h6
  have h29 : EA A B C B A D := «lemma:Euclid4» A B C B A D h7 h28
  have h30 : EE A C B D := («proposition:04» B A A B C D h24 h27 h29).1
  have h31 : EA B A C A B D := («proposition:04» B A A B C D h24 h27 h29).2.1
  have h32 : NC C A B := («lemma:NCorder» A B C h20).2.2.1
  have h33 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h32
  have h34 : EA C A B A B D := «lemma:equalanglestransitive» C A B B A C A B D h33 h31
  have h35 : NC A B D := («lemma:NCorder» D A B h23).2.1
  have h36 : EA A B D D B A := «lemma:ABCequalsCBA» A B D h35
  have h37 : EA C A B D B A := «lemma:equalanglestransitive» C A B A B D D B A h34 h36
  have h38 : NE A M := («lemma:betweennotequal» A M C h15).2.1
  have h39 : NE A C := («lemma:NCdistinct» A B C h20).2.2.1
  have h40 : (BE A M C) ∨ (M = C) ∨ (BE A C M) := Or.inl h15
  have h41 : RA A C M := «lemma:ray4» A M C (Or.inl h15) h39
  have h42 : NE A B := («lemma:NCdistinct» A B D h35).1
  have h43 : B = B := «cn:equalityreflexive» B
  have h44 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h43)
  have h45 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h43)) h42
  have h46 : EA C A B C A B := «lemma:equalanglesreflexive» C A B h32
  have h47 : EA C A B M A B := «lemma:equalangleshelper» C A B C A B M B h46 h41 h45
  have h48 : NE B M := («lemma:betweennotequal» B M D h18).2.1
  have h49 : NE B D := («lemma:NCdistinct» A B D h35).2.1
  have h50 : (BE B M D) ∨ (M = D) ∨ (BE B D M) := Or.inl h18
  have h51 : RA B D M := «lemma:ray4» B M D (Or.inl h18) h49
  have h52 : NE B A := «lemma:inequalitysymmetric» A B h42
  have h53 : A = A := «cn:equalityreflexive» A
  have h54 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h53)
  have h55 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h53)) h52
  have h56 : NC D B A := («lemma:NCorder» D A B h23).2.2.2.1
  have h57 : EA D B A D B A := «lemma:equalanglesreflexive» D B A h56
  have h58 : EA D B A M B A := «lemma:equalangleshelper» D B A D B A M A h57 h51 h55
  have h59 : EA M A B C A B := «lemma:equalanglessymmetric» C A B M A B h47
  have h60 : EA M A B D B A := «lemma:equalanglestransitive» M A B C A B D B A h59 h37
  have h61 : EA M A B M B A := «lemma:equalanglestransitive» M A B D B A M B A h60 h58
  have h62 : NC A C B := («lemma:NCorder» C A B h32).1
  have h63 : CO A C A := Or.inr (Or.inl h53)
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h65 : CO A C M := («lemma:collinearorder» A M C h64).2.2.2.1
  have h66 : NC A M B := «lemma:NChelper» A C B A M h62 h63 h65 h38
  have h67 : NC M A B := («lemma:NCorder» A M B h66).1
  have h68 : TR M A B := h67
  have h69 : EE M A M B := «proposition:06» M A B h68 h61
  have h70 : EE A M B M := («lemma:congruenceflip» M A M B h69).1
  have h71 : EE M A M C := («lemma:congruenceflip» A M M C h16).2.1
  have h72 : EE M C M A := «lemma:congruencesymmetric» M A M C h71
  have h73 : EE M B M D := («lemma:congruenceflip» B M M D h19).2.1
  have h74 : EE M D M B := «lemma:congruencesymmetric» M B M D h73
  have h75 : EE M B M A := «lemma:congruencesymmetric» M A M B h69
  have h76 : EE M B M C := «lemma:congruencetransitive» M B M A M C h75 h71
  have h77 : EE B M C M := («lemma:congruenceflip» M B M C h76).1
  have h78 : EE M C M B := «lemma:congruencesymmetric» M B M C h76
  have h79 : EE M C M D := «lemma:congruencetransitive» M C M B M D h78 h73
  have h80 : EE C M D M := («lemma:congruenceflip» M C M D h79).1
  have h81 : EE M D M C := «lemma:congruencesymmetric» M C M D h79
  have h82 : EE M D M A := «lemma:congruencetransitive» M D M C M A h81 h72
  have h83 : EE D M A M := («lemma:congruenceflip» M D M A h82).1
  have h84 : EE C D A B := «lemma:congruencesymmetric» A B C D h3
  have h85 : EE B C C D := «lemma:congruencetransitive» B C A B C D h25 h3
  have h86 : EE D A A B := «lemma:congruencesymmetric» A B D A h5
  have h87 : EE C D D A := «lemma:congruencetransitive» C D A B D A h84 h5
  have h88 : NC B D C := («lemma:NCorder» B C D h21).2.2.2.1
  have h89 : D = D := «cn:equalityreflexive» D
  have h90 : CO B D B := Or.inr (Or.inl h43)
  have h91 : CO B M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
  have h92 : CO B D M := («lemma:collinearorder» B M D h91).2.2.2.1
  have h93 : NC B M C := «lemma:NChelper» B D C B M h88 h90 h92 h48
  have h94 : NC B C M := («lemma:NCorder» B M C h93).2.2.2.1
  have h95 : NC C A D := («lemma:NCorder» C D A h22).2.2.2.1
  have h96 : C = C := «cn:equalityreflexive» C
  have h97 : CO C A C := Or.inr (Or.inl h96)
  have h98 : CO C M A := («lemma:collinearorder» A C M h65).2.1
  have h99 : CO C A M := («lemma:collinearorder» A C M h65).1
  have h100 : NE M C := («lemma:betweennotequal» A M C h15).1
  have h101 : NE C M := «lemma:inequalitysymmetric» M C h100
  have h102 : NC C M D := «lemma:NChelper» C A D C M h95 h97 h99 h101
  have h103 : NC C D M := («lemma:NCorder» C M D h102).2.2.2.1
  have h104 : CO D B D := Or.inr (Or.inl h89)
  have h105 : CO D M B := («lemma:collinearorder» B D M h92).2.1
  have h106 : CO D B M := («lemma:collinearorder» B D M h92).1
  have h107 : NE M D := («lemma:betweennotequal» B M D h18).1
  have h108 : NE D M := «lemma:inequalitysymmetric» M D h107
  have h109 : NC D M A := «lemma:NChelper» D B A D M h56 h104 h106 h108
  have h110 : NC D A M := («lemma:NCorder» D M A h109).2.2.2.1
  have h111 : NC A B M := («lemma:NCorder» M A B h67).2.1
  have h112 : NE B C := («lemma:NCdistinct» B C M h94).1
  have h113 : NE C D := («lemma:NCdistinct» C D M h103).1
  have h114 : NE D A := («lemma:NCdistinct» D A M h110).1
  obtain ⟨E, h115⟩ := «proposition:10» A B h42
  have h116 : BE A E B := h115.1
  have h117 : EE E A E B := h115.2
  have h118 : EE A E B E := («lemma:congruenceflip» E A E B h117).1
  have h119 : CO A B A := Or.inr (Or.inl h53)
  have h120 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
  have h121 : CO A B E := («lemma:collinearorder» A E B h120).2.2.2.1
  have h122 : NE A E := («lemma:betweennotequal» A E B h116).2.1
  have h123 : NC A E M := «lemma:NChelper» A B M A E h111 h119 h121 h122
  have h124 : NE E M := («lemma:NCdistinct» A E M h123).2.1
  have h125 : RR A E M := ⟨B, h116, h118, h70, h124⟩
  obtain ⟨F, h126⟩ := «proposition:10» B C h112
  have h127 : BE B F C := h126.1
  have h128 : EE F B F C := h126.2
  have h129 : EE B F C F := («lemma:congruenceflip» F B F C h128).1
  have h130 : CO B C B := Or.inr (Or.inl h43)
  have h131 : CO B F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h127))))
  have h132 : CO B C F := («lemma:collinearorder» B F C h131).2.2.2.1
  have h133 : NE B F := («lemma:betweennotequal» B F C h127).2.1
  have h134 : NC B F M := «lemma:NChelper» B C M B F h94 h130 h132 h133
  have h135 : NE F M := («lemma:NCdistinct» B F M h134).2.1
  have h136 : RR B F M := ⟨C, h127, h129, h77, h135⟩
  obtain ⟨G, h137⟩ := «proposition:10» C D h113
  have h138 : BE C G D := h137.1
  have h139 : EE G C G D := h137.2
  have h140 : EE C G D G := («lemma:congruenceflip» G C G D h139).1
  have h141 : CO C D C := Or.inr (Or.inl h96)
  have h142 : CO C G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h138))))
  have h143 : CO C D G := («lemma:collinearorder» C G D h142).2.2.2.1
  have h144 : NE C G := («lemma:betweennotequal» C G D h138).2.1
  have h145 : NC C G M := «lemma:NChelper» C D M C G h103 h141 h143 h144
  have h146 : NE G M := («lemma:NCdistinct» C G M h145).2.1
  have h147 : RR C G M := ⟨D, h138, h140, h80, h146⟩
  obtain ⟨H, h148⟩ := «proposition:10» D A h114
  have h149 : BE D H A := h148.1
  have h150 : EE H D H A := h148.2
  have h151 : EE D H A H := («lemma:congruenceflip» H D H A h150).1
  have h152 : CO D A D := Or.inr (Or.inl h89)
  have h153 : CO D H A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h149))))
  have h154 : CO D A H := («lemma:collinearorder» D H A h153).2.2.2.1
  have h155 : NE D H := («lemma:betweennotequal» D H A h149).2.1
  have h156 : NC D H M := «lemma:NChelper» D A M D H h110 h152 h154 h155
  have h157 : NE H M := («lemma:NCdistinct» D H M h156).2.1
  have h158 : RR D H M := ⟨A, h149, h151, h83, h157⟩
  have h159 : NC A M B := («lemma:NCorder» M A B h67).1
  have h160 : TR A M B := h159
  have h161 : NC B M C := («lemma:NCorder» B C M h94).2.2.2.1
  have h162 : TR B M C := h161
  have h163 : EA M A B M B C := («proposition:08» A M B B M C h160 h162 h70 h4 h76).1
  have h164 : EA M A B M A B := «lemma:equalanglesreflexive» M A B h67
  have h165 : (BE A E B) ∨ (E = B) ∨ (BE A B E) := Or.inl h116
  have h166 : RA A B E := «lemma:ray4» A E B (Or.inl h116) h42
  have h167 : M = M := «cn:equalityreflexive» M
  have h168 : (BE A M M) ∨ (M = M) ∨ (BE A M M) := Or.inr (Or.inl h167)
  have h169 : RA A M M := «lemma:ray4» A M M (Or.inr (Or.inl h167)) h38
  have h170 : EA M A B M A E := «lemma:equalangleshelper» M A B M A B M E h164 h169 h166
  have h171 : NC M B C := («lemma:NCorder» B M C h161).1
  have h172 : EA M B C M B C := «lemma:equalanglesreflexive» M B C h171
  have h173 : NE B C := («lemma:NCdistinct» B C M h94).1
  have h174 : (BE B F C) ∨ (F = C) ∨ (BE B C F) := Or.inl h127
  have h175 : RA B C F := «lemma:ray4» B F C (Or.inl h127) h173
  have h176 : (BE B M M) ∨ (M = M) ∨ (BE B M M) := Or.inr (Or.inl h167)
  have h177 : RA B M M := «lemma:ray4» B M M (Or.inr (Or.inl h167)) h48
  have h178 : EA M B C M B F := «lemma:equalangleshelper» M B C M B C M F h172 h177 h175
  have h179 : EA M A E M A B := «lemma:equalanglessymmetric» M A B M A E h170
  have h180 : EA M A E M B C := «lemma:equalanglestransitive» M A E M A B M B C h179 h163
  have h181 : EA M A E M B F := «lemma:equalanglestransitive» M A E M B C M B F h180 h178
  have h182 : RR M E A := «lemma:8.2» A E M h125
  have h183 : RR M F B := «lemma:8.2» B F M h136
  have h184 : NC M E A := «lemma:rightangleNC» M E A h182
  have h185 : EA A E M B F M := «lemma:Euclid4» A E M B F M h125 h136
  have h186 : NC M A E := («lemma:NCorder» A E M h123).2.2.1
  have h187 : TR M A E := h186
  have h188 : NC B F M := «lemma:rightangleNC» B F M h136
  have h189 : NC M B F := («lemma:NCorder» B F M h188).2.2.1
  have h190 : TR M B F := h189
  have h191 : (EE A E B F) ∧ (EE M E M F) ∧ (EA A M E B M F) := «proposition:26B» M A E M B F h187 h190 h181 h185 h69
  have h192 : EE M E M F := h191.2.1
  have h193 : NC B M C := («lemma:NCorder» M B C h171).1
  have h194 : TR B M C := h193
  have h195 : NC C M D := («lemma:NCorder» C D M h103).2.2.2.1
  have h196 : TR C M D := h195
  have h197 : EA M B C M C D := («proposition:08» B M C C M D h194 h196 h77 h85 h79).1
  have h198 : EA M B C M B C := «lemma:equalanglesreflexive» M B C h171
  have h199 : (BE B F C) ∨ (F = C) ∨ (BE B C F) := h174
  have h200 : RA B C F := «lemma:ray4» B F C (Or.inl h127) h173
  have h201 : M = M := «cn:equalityreflexive» M
  have h202 : (BE B M M) ∨ (M = M) ∨ (BE B M M) := h176
  have h203 : RA B M M := «lemma:ray4» B M M (Or.inr (Or.inl h201)) h48
  have h204 : EA M B C M B F := «lemma:equalangleshelper» M B C M B C M F h198 h203 h200
  have h205 : NC M C D := («lemma:NCorder» C M D h195).1
  have h206 : EA M C D M C D := «lemma:equalanglesreflexive» M C D h205
  have h207 : NE C D := («lemma:NCdistinct» C D M h103).1
  have h208 : (BE C G D) ∨ (G = D) ∨ (BE C D G) := Or.inl h138
  have h209 : RA C D G := «lemma:ray4» C G D (Or.inl h138) h207
  have h210 : (BE C M M) ∨ (M = M) ∨ (BE C M M) := Or.inr (Or.inl h167)
  have h211 : RA C M M := «lemma:ray4» C M M (Or.inr (Or.inl h201)) h101
  have h212 : EA M C D M C G := «lemma:equalangleshelper» M C D M C D M G h206 h211 h209
  have h213 : EA M B F M B C := «lemma:equalanglessymmetric» M B C M B F h204
  have h214 : EA M B F M C D := «lemma:equalanglestransitive» M B F M B C M C D h213 h197
  have h215 : EA M B F M C G := «lemma:equalanglestransitive» M B F M C D M C G h214 h212
  have h216 : RR M F B := «lemma:8.2» B F M h136
  have h217 : RR M G C := «lemma:8.2» C G M h147
  have h218 : NC M F B := «lemma:rightangleNC» M F B h216
  have h219 : EA B F M C G M := «lemma:Euclid4» B F M C G M h136 h147
  have h220 : NC M B F := («lemma:NCorder» B F M h188).2.2.1
  have h221 : TR M B F := h220
  have h222 : NC C G M := «lemma:rightangleNC» C G M h147
  have h223 : NC M C G := («lemma:NCorder» C G M h222).2.2.1
  have h224 : TR M C G := h223
  have h225 : (EE B F C G) ∧ (EE M F M G) ∧ (EA B M F C M G) := «proposition:26B» M B F M C G h221 h224 h215 h219 h76
  have h226 : EE M F M G := h225.2.1
  have h227 : NC C M D := («lemma:NCorder» M C D h205).1
  have h228 : TR C M D := h227
  have h229 : NC D M A := («lemma:NCorder» D A M h110).2.2.2.1
  have h230 : TR D M A := h229
  have h231 : EA M C D M D A := («proposition:08» C M D D M A h228 h230 h80 h87 h82).1
  have h232 : EA M C D M C D := «lemma:equalanglesreflexive» M C D h205
  have h233 : (BE C G D) ∨ (G = D) ∨ (BE C D G) := h208
  have h234 : RA C D G := «lemma:ray4» C G D (Or.inl h138) h207
  have h235 : M = M := «cn:equalityreflexive» M
  have h236 : (BE C M M) ∨ (M = M) ∨ (BE C M M) := h210
  have h237 : RA C M M := «lemma:ray4» C M M (Or.inr (Or.inl h235)) h101
  have h238 : EA M C D M C G := «lemma:equalangleshelper» M C D M C D M G h232 h237 h234
  have h239 : NC M D A := («lemma:NCorder» D M A h229).1
  have h240 : EA M D A M D A := «lemma:equalanglesreflexive» M D A h239
  have h241 : NE D A := («lemma:NCdistinct» D A M h110).1
  have h242 : (BE D H A) ∨ (H = A) ∨ (BE D A H) := Or.inl h149
  have h243 : RA D A H := «lemma:ray4» D H A (Or.inl h149) h241
  have h244 : (BE D M M) ∨ (M = M) ∨ (BE D M M) := Or.inr (Or.inl h167)
  have h245 : RA D M M := «lemma:ray4» D M M (Or.inr (Or.inl h235)) h108
  have h246 : EA M D A M D H := «lemma:equalangleshelper» M D A M D A M H h240 h245 h243
  have h247 : EA M C G M C D := «lemma:equalanglessymmetric» M C D M C G h238
  have h248 : EA M C G M D A := «lemma:equalanglestransitive» M C G M C D M D A h247 h231
  have h249 : EA M C G M D H := «lemma:equalanglestransitive» M C G M D A M D H h248 h246
  have h250 : RR M G C := «lemma:8.2» C G M h147
  have h251 : RR M H D := «lemma:8.2» D H M h158
  have h252 : NC M G C := «lemma:rightangleNC» M G C h250
  have h253 : EA C G M D H M := «lemma:Euclid4» C G M D H M h147 h158
  have h254 : NC M C G := («lemma:NCorder» C G M h222).2.2.1
  have h255 : TR M C G := h254
  have h256 : NC D H M := «lemma:rightangleNC» D H M h158
  have h257 : NC M D H := («lemma:NCorder» D H M h256).2.2.1
  have h258 : TR M D H := h257
  have h259 : (EE C G D H) ∧ (EE M G M H) ∧ (EA C M G D M H) := «proposition:26B» M C G M D H h255 h258 h249 h253 h79
  have h260 : EE M G M H := h259.2.1
  have h261 : NE M E := «lemma:inequalitysymmetric» E M h124
  obtain ⟨J, h262⟩ := «postulate:Euclid3» M E h261
  have h263 : EE M E M E := «cn:congruencereflexive» M E
  have h264 : ON E J := ⟨M, E, M, h262, h263, h261⟩
  have h265 : EE M F M E := «lemma:congruencesymmetric» M E M F h192
  have h266 : ON F J := ⟨M, E, M, h262, h265, h261⟩
  have h267 : EE M E M G := «lemma:congruencetransitive» M E M F M G h192 h226
  have h268 : EE M G M E := «lemma:congruencesymmetric» M E M G h267
  have h269 : ON G J := ⟨M, E, M, h262, h268, h261⟩
  have h270 : EE M E M H := «lemma:congruencetransitive» M E M G M H h267 h260
  have h271 : EE M H M E := «lemma:congruencesymmetric» M E M H h270
  have h272 : ON H J := ⟨M, E, M, h262, h271, h261⟩
  have h273 : TA A B J E := «lemma:III.16C» J M M E E A B h262 h264 h116 h125
  have h274 : TA B C J F := «lemma:III.16C» J M M E F B C h262 h266 h127 h136
  have h275 : TA C D J G := «lemma:III.16C» J M M E G C D h262 h269 h138 h147
  have h276 : TA D A J H := «lemma:III.16C» J M M E H D A h262 h272 h149 h158
  have h277 : (CI J M M E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C D J G) ∧ (TA D A J H) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G D) ∧ (BE D H A) := ⟨h262, h273, h274, h275, h276, h116, h127, h138, h149⟩
  exact ⟨J, M, E, F, G, H, h277⟩

end Euclid
