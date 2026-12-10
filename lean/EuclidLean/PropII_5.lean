import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6c
import EuclidLean.L_8_3
import EuclidLean.L_EFreflexive
import EuclidLean.L_PGrectangle
import EuclidLean.L_PGrotate
import EuclidLean.L_PGstack
import EuclidLean.L_PGsymmetric
import EuclidLean.L_TWassociative2
import EuclidLean.L_TWcommutative
import EuclidLean.L_TWsubstitution
import EuclidLean.L_TWunique
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray4
import EuclidLean.L_rectanglecut
import EuclidLean.L_rectangleexists
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_rectanglereverse
import EuclidLean.L_rectanglerotate
import EuclidLean.L_rectanglesequal
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.Prop01
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:II.5» (A C B D p q r s a b c d e f g h : 𝕄) (h1 : BE A C B) (h2 : EE A C C B) (h3 : BE C D B) (h4 : RE p q r s) (h5 : EE p q A D) (h6 : EE q r D B) (h7 : SQ a b c d) (h8 : EE a b C D) (h9 : SQ e f g h) (h10 : EE e f C B) :
    TW p q r s a b c d e f g h := by
  have h11 : BE A D B := «lemma:3.5b» A C B D h1 h3
  have h12 : BE A C D := «lemma:3.6c» A C B D h1 h3
  have h13 : NE A B := («lemma:betweennotequal» A D B h11).2.2
  have h14 : NE C B := («lemma:betweennotequal» A C B h1).1
  obtain ⟨R, h15⟩ := «proposition:01» A B h13
  have h16 : TR A B R := h15.2
  have h17 : NC A B R := h16
  obtain ⟨F, Z, h18⟩ := «lemma:rectangleexists» A B C B R h13 h14 h17
  have h19 : RE A B F Z := h18.1
  have h20 : EE B F C B := h18.2.1
  obtain ⟨E, h21⟩ := «lemma:rectanglecut» A B F Z C h19 h1
  have h22 : BE Z E F := h21.1
  have h23 : RE A C E Z := h21.2.1
  have h24 : RE C B F E := h21.2.2.1
  have h25 : BE B D C := «axiom:betweennesssymmetry» C D B h3
  have h26 : EE B D B D := «cn:congruencereflexive» B D
  have h27 : LT B D B C := ⟨D, h25, h26⟩
  have h28 : EE C B B F := «lemma:congruencesymmetric» B F C B h20
  have h29 : EE B C B F := («lemma:congruenceflip» C B B F h28).2.1
  have h30 : LT B D B F := «lemma:lessthancongruence» B D B C B F h27 h29
  obtain ⟨M, h31⟩ := id h30
  have h32 : BE B M F := h31.1
  have h33 : EE B M B D := h31.2
  have h34 : RE B F E C := «lemma:rectanglerotate» C B F E h24
  obtain ⟨L, h35⟩ := «lemma:rectanglecut» B F E C M h34 h32
  have h36 : BE C L E := h35.1
  have h37 : RE B M L C := h35.2.1
  have h38 : RE M F E L := h35.2.2.1
  have h39 : EE C L B M := h35.2.2.2
  have h40 : RE C L M B := «lemma:rectanglereverse» B M L C h37
  have h41 : RE L M B C := «lemma:rectanglerotate» C L M B h40
  have h42 : RE C B M L := «lemma:rectanglereverse» L M B C h41
  obtain ⟨H, h43⟩ := «lemma:rectanglecut» C B M L D h42 h3
  have h44 : BE L H M := h43.1
  have h45 : RE C D H L := h43.2.1
  have h46 : EE L H C D := h43.2.2.2
  have h47 : RE C E Z A := «lemma:rectanglerotate» A C E Z h23
  obtain ⟨K, h48⟩ := «lemma:rectanglecut» C E Z A L h47 h36
  have h49 : BE A K Z := h48.1
  have h50 : RE C L K A := h48.2.1
  have h51 : RE L E F M := «lemma:rectanglereverse» M F E L h38
  have h52 : RE E F M L := «lemma:rectanglerotate» L E F M h51
  have h53 : RE L M F E := «lemma:rectanglereverse» E F M L h52
  obtain ⟨G, h54⟩ := «lemma:rectanglecut» L M F E H h53 h44
  have h55 : BE E G F := h54.1
  have h56 : RE L H G E := h54.2.1
  have h57 : RE H M F G := h54.2.2.1
  have h58 : PG C L K A := «lemma:rectangleparallelogram» C L K A h50
  have h59 : PG C D H L := «lemma:rectangleparallelogram» C D H L h45
  have h60 : PG K A C L := «lemma:PGsymmetric» C L K A h58
  have h61 : PG H L C D := «lemma:PGsymmetric» C D H L h59
  have h62 : PG L C D H := «lemma:PGrotate» H L C D h61
  have h63 : (PG K A D H) ∧ (BE K L H) := «lemma:PGstack» K A C L D H h60 h62 h12
  have h64 : PG K A D H := h63.1
  have h65 : BE K L H := h63.2
  have h66 : PG A D H K := «lemma:PGrotate» K A D H h64
  have h67 : (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (RR K A C) ∧ (CR C K L A) := h50
  have h68 : RR K A C := h67.2.2.2.1
  have h69 : NE A C := («lemma:betweennotequal» A C D h12).2.1
  have h70 : (BE A C D) ∨ (D = C) ∨ (BE A D C) := Or.inl h12
  have h71 : RA A C D := «lemma:ray4» A D C (Or.inr (Or.inr (h12))) h69
  have h72 : RR K A D := «lemma:8.3» K A C D h68 h71
  have h73 : RE A D H K := «lemma:PGrectangle» A D H K h66 h72
  have h74 : RE A K L C := «lemma:rectanglereverse» C L K A h50
  have h75 : RE K L C A := «lemma:rectanglerotate» A K L C h74
  have h76 : RE A C L K := «lemma:rectanglereverse» K L C A h75
  have h77 : RE C E F B := «lemma:rectanglereverse» B F E C h34
  have h78 : (RR B C E) ∧ (RR C E F) ∧ (RR E F B) ∧ (RR F B C) ∧ (CR C F E B) := h77
  have h79 : CR C F E B := h78.2.2.2.2
  obtain ⟨i, h80⟩ := id h79
  have h81 : BE C i F := h80.1
  have h82 : BE E i B := h80.2
  have h83 : RR C E F := h78.2.1
  have h84 : NC C E F := «lemma:rightangleNC» C E F h83
  have h85 : EF C E F B C E F B := «lemma:EFreflexive» C i F E B h81 h82 h84
  have h86 : (RR B C L) ∧ (RR C L M) ∧ (RR L M B) ∧ (RR M B C) ∧ (CR C M L B) := h40
  have h87 : CR C M L B := h86.2.2.2.2
  obtain ⟨j, h88⟩ := id h87
  have h89 : BE C j M := h88.1
  have h90 : BE L j B := h88.2
  have h91 : RR C L M := h86.2.1
  have h92 : NC C L M := «lemma:rightangleNC» C L M h91
  have h93 : EF C L M B C L M B := «lemma:EFreflexive» C j M L B h89 h90 h92
  have h94 : (RR M L E) ∧ (RR L E F) ∧ (RR E F M) ∧ (RR F M L) ∧ (CR L F E M) := h51
  have h95 : CR L F E M := h94.2.2.2.2
  obtain ⟨k, h96⟩ := id h95
  have h97 : BE L k F := h96.1
  have h98 : BE E k M := h96.2
  have h99 : RR L E F := h94.2.1
  have h100 : NC L E F := «lemma:rightangleNC» L E F h99
  have h101 : EF L E F M L E F M := «lemma:EFreflexive» L k F E M h97 h98 h100
  have h102 : (RR L C B) ∧ (RR C B M) ∧ (RR B M L) ∧ (RR M L C) ∧ (CR C M B L) := h42
  have h103 : CR C M B L := h102.2.2.2.2
  obtain ⟨l, h104⟩ := id h103
  have h105 : BE C l M := h104.1
  have h106 : BE B l L := h104.2
  have h107 : RR C B M := h102.2.1
  have h108 : NC C B M := «lemma:rightangleNC» C B M h107
  have h109 : EF C B M L C B M L := «lemma:EFreflexive» C l M B L h105 h106 h108
  have h110 : (RR E L M) ∧ (RR L M F) ∧ (RR M F E) ∧ (RR F E L) ∧ (CR L F M E) := h53
  have h111 : CR L F M E := h110.2.2.2.2
  obtain ⟨m, h112⟩ := id h111
  have h113 : BE L m F := h112.1
  have h114 : BE M m E := h112.2
  have h115 : RR L M F := h110.2.1
  have h116 : NC L M F := «lemma:rightangleNC» L M F h115
  have h117 : EF L M F E L M F E := «lemma:EFreflexive» L m F M E h113 h114 h116
  have h118 : (RR E C B) ∧ (RR C B F) ∧ (RR B F E) ∧ (RR F E C) ∧ (CR C F B E) := h24
  have h119 : CR C F B E := h118.2.2.2.2
  obtain ⟨n, h120⟩ := id h119
  have h121 : BE C n F := h120.1
  have h122 : BE B n E := h120.2
  have h123 : RR C B F := h118.2.1
  have h124 : NC C B F := «lemma:rightangleNC» C B F h123
  have h125 : EF C B F E C B F E := «lemma:EFreflexive» C n F B E h121 h122 h124
  have h126 : (RR E L H) ∧ (RR L H G) ∧ (RR H G E) ∧ (RR G E L) ∧ (CR L G H E) := h56
  have h127 : CR L G H E := h126.2.2.2.2
  obtain ⟨o, h128⟩ := id h127
  have h129 : BE L o G := h128.1
  have h130 : BE H o E := h128.2
  have h131 : RR L H G := h126.2.1
  have h132 : NC L H G := «lemma:rightangleNC» L H G h131
  have h133 : EF L H G E L H G E := «lemma:EFreflexive» L o G H E h129 h130 h132
  have h134 : (RR G H M) ∧ (RR H M F) ∧ (RR M F G) ∧ (RR F G H) ∧ (CR H F M G) := h57
  have h135 : CR H F M G := h134.2.2.2.2
  obtain ⟨t, h136⟩ := id h135
  have h137 : BE H t F := h136.1
  have h138 : BE M t G := h136.2
  have h139 : RR H M F := h134.2.1
  have h140 : NC H M F := «lemma:rightangleNC» H M F h139
  have h141 : EF H M F G H M F G := «lemma:EFreflexive» H t F M G h137 h138 h140
  have h142 : (RR K A C) ∧ (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (CR A L C K) := h76
  have h143 : CR A L C K := h142.2.2.2.2
  obtain ⟨u, h144⟩ := id h143
  have h145 : BE A u L := h144.1
  have h146 : BE C u K := h144.2
  have h147 : RR A C L := h67.1
  have h148 : NC A C L := «lemma:rightangleNC» A C L h147
  have h149 : EF A C L K A C L K := «lemma:EFreflexive» A u L C K h145 h146 h148
  have h150 : (RR L C D) ∧ (RR C D H) ∧ (RR D H L) ∧ (RR H L C) ∧ (CR C H D L) := h45
  have h151 : CR C H D L := h150.2.2.2.2
  obtain ⟨v, h152⟩ := id h151
  have h153 : BE C v H := h152.1
  have h154 : BE D v L := h152.2
  have h155 : RR C D H := h150.2.1
  have h156 : NC C D H := «lemma:rightangleNC» C D H h155
  have h157 : EF C D H L C D H L := «lemma:EFreflexive» C v H D L h153 h154 h156
  have h158 : (RR K A D) ∧ (RR A D H) ∧ (RR D H K) ∧ (RR H K A) ∧ (CR A H D K) := h73
  have h159 : CR A H D K := h158.2.2.2.2
  obtain ⟨w, h160⟩ := id h159
  have h161 : BE A w H := h160.1
  have h162 : BE D w K := h160.2
  have h163 : RR A D H := h158.2.1
  have h164 : NC A D H := «lemma:rightangleNC» A D H h163
  have h165 : EF A D H K A D H K := «lemma:EFreflexive» A w H D K h161 h162 h164
  have h166 : PG C E F B := «lemma:rectangleparallelogram» C E F B h77
  have h167 : PG C L M B := «lemma:rectangleparallelogram» C L M B h40
  have h168 : PG L E F M := «lemma:rectangleparallelogram» L E F M h51
  have h169 : PG L M F E := «lemma:rectangleparallelogram» L M F E h53
  have h170 : PG L H G E := «lemma:rectangleparallelogram» L H G E h56
  have h171 : PG H M F G := «lemma:rectangleparallelogram» H M F G h57
  have h172 : PG A C L K := «lemma:rectangleparallelogram» A C L K h76
  have h173 : PG C B M L := «lemma:rectangleparallelogram» C B M L h42
  have h174 : EF C B M L C B M L := «axiom:EFsymmetric» C B M L C B M L h109
  have h175 : EF C B M L C L M B := («axiom:EFpermutation» C B M L C B M L h174).2.2.2.2.2.2
  have h176 : EF C L M B C B M L := «axiom:EFsymmetric» C B M L C L M B h175
  have h177 : EF L M F E L M F E := «axiom:EFsymmetric» L M F E L M F E h117
  have h178 : EF L M F E L E F M := («axiom:EFpermutation» L M F E L M F E h177).2.2.2.2.2.2
  have h179 : EF L E F M L M F E := «axiom:EFsymmetric» L M F E L E F M h178
  have h180 : EF C B F E C B F E := «axiom:EFsymmetric» C B F E C B F E h125
  have h181 : EF C B F E C E F B := («axiom:EFpermutation» C B F E C B F E h180).2.2.2.2.2.2
  have h182 : EF C E F B C B F E := «axiom:EFsymmetric» C B F E C E F B h181
  have h183 : TW C B M L L M F E C B F E := ⟨C, E, F, B, L, M, h166, h36, h32, h167, h168, h176, h179, h182⟩
  have h184 : TW L H G E H M F G L M F E := ⟨L, M, F, E, H, G, h169, h44, h55, h170, h171, h133, h141, h177⟩
  have h185 : TW A C L K C D H L A D H K := ⟨A, D, H, K, C, L, h66, h12, h65, h172, h59, h149, h157, h165⟩
  have h186 : TW H M F G L H G E L M F E := «lemma:TWcommutative» L H G E H M F G L M F E h184
  obtain ⟨T, U, V, W, h187⟩ := «lemma:TWassociative2» C B M L L M F E C B F E H M F G L H G E h183 h186
  have h188 : TW C B M L H M F G T U V W := h187.1
  have h189 : TW T U V W L H G E C B F E := h187.2
  have h190 : EE C L B D := «lemma:congruencetransitive» C L B M B D h39 h33
  have h191 : EE B M C L := «lemma:congruencesymmetric» C L B M h39
  have h192 : EE C B A C := «lemma:congruencesymmetric» A C C B h2
  have h193 : EE A C C B := h2
  have h194 : EF A C L K C B M L := «lemma:rectanglesequal» A C L K C B M L h76 h42 h193 h39
  have h195 : EE D B D B := «cn:congruencereflexive» D B
  have h196 : EE B D B M := «lemma:congruencesymmetric» B M B D h33
  have h197 : EE B C B F := h29
  have h198 : EE B F B C := («lemma:congruenceflip» B F C B h20).2.2
  have h199 : EE M F D C := «lemma:differenceofparts» B M B D F C h33 h198 h32 h25
  have h200 : EE D C M F := «lemma:congruencesymmetric» M F D C h199
  have h201 : EE C D M F := («lemma:congruenceflip» D C M F h200).2.1
  have h202 : (EE C L D H) ∧ (EE C D L H) ∧ (EA D C L L H D) ∧ (EA C L H H D C) ∧ (TC D C L L H D) := «proposition:34» C D H L h59
  have h203 : EE C L D H := h202.1
  have h204 : EE D H C L := «lemma:congruencesymmetric» C L D H h203
  have h205 : EE D H B M := «lemma:congruencetransitive» D H C L B M h204 h39
  have h206 : PG C B M L := «lemma:rectangleparallelogram» C B M L h42
  have h207 : (EE C L B M) ∧ (EE C B L M) ∧ (EA B C L L M B) ∧ (EA C L M M B C) ∧ (TC B C L L M B) := «proposition:34» C B M L h206
  have h208 : EE C B L M := h207.2.1
  have h209 : EE L M C B := «lemma:congruencesymmetric» C B L M h208
  have h210 : BE B D C := h25
  have h211 : BE C D B := h3
  have h212 : EE H M D B := «lemma:differenceofparts» L H C D M B h46 h209 h44 h211
  have h213 : (EE H G M F) ∧ (EE H M G F) ∧ (EA M H G G F M) ∧ (EA H G F F M H) ∧ (TC M H G G F M) := «proposition:34» H M F G h171
  have h214 : EE H M G F := h213.2.1
  have h215 : EE G F H M := «lemma:congruencesymmetric» H M G F h214
  have h216 : EE F G H M := («lemma:congruenceflip» G F H M h215).2.1
  have h217 : EE F G D B := «lemma:congruencetransitive» F G H M D B h216 h212
  have h218 : EE D B B M := («lemma:congruenceflip» B D B M h196).2.1
  have h219 : EE F G B M := «lemma:congruencetransitive» F G D B B M h217 h218
  have h220 : EE B M F G := «lemma:congruencesymmetric» F G B M h219
  have h221 : EE D H F G := «lemma:congruencetransitive» D H B M F G h205 h220
  have h222 : RE M F G H := «lemma:rectanglerotate» H M F G h57
  have h223 : EF C D H L M F G H := «lemma:rectanglesequal» C D H L M F G H h45 h222 h201 h221
  have h224 : EF C D H L H M F G := («axiom:EFpermutation» C D H L M F G H h223).2.2.2.2.1
  have h225 : EF C B M L C B M L := h109
  have h226 : EF H M F G H M F G := h141
  have h227 : EF A D H K A D H K := h165
  have h228 : TW C B M L H M F G A D H K := «lemma:TWsubstitution» A C L K C D H L A D H K C B M L H M F G A D H K h185 h194 h224 h227
  have h229 : EF T U V W A D H K := «lemma:TWunique» C B M L H M F G T U V W A D H K h188 h228
  have h230 : EF L H G E L H G E := h133
  have h231 : EF C B F E C B F E := h125
  have h232 : TW A D H K L H G E C B F E := «lemma:TWsubstitution» T U V W L H G E C B F E A D H K L H G E C B F E h189 h229 h230 h231
  have h233 : EE D H D B := «lemma:congruencetransitive» D H F G D B h221 h217
  have h234 : EE D B q r := «lemma:congruencesymmetric» q r D B h6
  have h235 : EE D H q r := «lemma:congruencetransitive» D H D B q r h233 h234
  have h236 : EE A D p q := «lemma:congruencesymmetric» p q A D h5
  have h237 : EF A D H K p q r s := «lemma:rectanglesequal» A D H K p q r s h73 h4 h236 h235
  have h238 : RE a b c d := «lemma:squarerectangle» a b c d h7
  have h239 : RE e f g h := «lemma:squarerectangle» e f g h h9
  have h240 : EE C D a b := «lemma:congruencesymmetric» a b C D h8
  have h241 : EE L H a b := «lemma:congruencetransitive» L H C D a b h46 h240
  have h242 : (EE L E H G) ∧ (EE L H E G) ∧ (EA H L E E G H) ∧ (EA L E G G H L) ∧ (TC H L E E G H) := «proposition:34» L H G E h170
  have h243 : EE L E H G := h242.1
  have h244 : PG M F E L := «lemma:rectangleparallelogram» M F E L h38
  have h245 : (EE M L F E) ∧ (EE M F L E) ∧ (EA F M L L E F) ∧ (EA M L E E F M) ∧ (TC F M L L E F) := «proposition:34» M F E L h244
  have h246 : EE M F L E := h245.2.1
  have h247 : EE H G L E := «lemma:congruencesymmetric» L E H G h243
  have h248 : EE L E M F := «lemma:congruencesymmetric» M F L E h246
  have h249 : EE H G M F := «lemma:congruencetransitive» H G L E M F h247 h248
  have h250 : EE H G D C := «lemma:congruencetransitive» H G M F D C h249 h199
  have h251 : EE D C C D := «cn:equalityreverse» D C
  have h252 : EE H G C D := «lemma:congruencetransitive» H G D C C D h250 h251
  have h253 : EE H G a b := «lemma:congruencetransitive» H G C D a b h252 h240
  have h254 : (EE a b c d) ∧ (EE a b b c) ∧ (EE a b d a) ∧ (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) := h7
  have h255 : EE a b b c := h254.2.1
  have h256 : EE H G b c := «lemma:congruencetransitive» H G a b b c h253 h255
  have h257 : EF L H G E a b c d := «lemma:rectanglesequal» L H G E a b c d h56 h238 h241 h256
  have h258 : EE C B e f := «lemma:congruencesymmetric» e f C B h10
  have h259 : (EE e f g h) ∧ (EE e f f g) ∧ (EE e f h e) ∧ (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) := h9
  have h260 : EE e f f g := h259.2.1
  have h261 : EE B F e f := «lemma:congruencetransitive» B F C B e f h20 h258
  have h262 : EE B F f g := «lemma:congruencetransitive» B F e f f g h261 h260
  have h263 : EF C B F E e f g h := «lemma:rectanglesequal» C B F E e f g h h24 h239 h258 h262
  have h264 : TW p q r s a b c d e f g h := «lemma:TWsubstitution» A D H K L H G E C B F E p q r s a b c d e f g h h232 h237 h257 h263
  exact h264

end Euclid
