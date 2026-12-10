import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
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

theorem «proposition:II.6» (A C B D p q r s a b c d e f g h : 𝕄) (h1 : BE A C B) (h2 : EE A C C B) (h3 : BE A B D) (h4 : RE p q r s) (h5 : EE p q A D) (h6 : EE q r D B) (h7 : SQ a b c d) (h8 : EE a b C B) (h9 : SQ e f g h) (h10 : EE e f C D) :
    TW p q r s a b c d e f g h := by
  have h11 : BE A C D := «lemma:3.6b» A C B D h1 h3
  have h12 : BE C B D := «lemma:3.6a» A C B D h1 h3
  have h13 : NE A D := («lemma:betweennotequal» A C D h11).2.2
  have h14 : NE C D := («lemma:betweennotequal» A C D h11).1
  obtain ⟨R, h15⟩ := «proposition:01» A D h13
  have h16 : TR A D R := h15.2
  have h17 : NC A D R := h16
  obtain ⟨F, Z, h18⟩ := «lemma:rectangleexists» A D C D R h13 h14 h17
  have h19 : RE A D F Z := h18.1
  have h20 : EE D F C D := h18.2.1
  obtain ⟨E, h21⟩ := «lemma:rectanglecut» A D F Z C h19 h11
  have h22 : BE Z E F := h21.1
  have h23 : RE A C E Z := h21.2.1
  have h24 : RE C D F E := h21.2.2.1
  have h25 : BE D B C := «axiom:betweennesssymmetry» C B D h12
  have h26 : EE D B D B := «cn:congruencereflexive» D B
  have h27 : LT D B D C := ⟨B, h25, h26⟩
  have h28 : EE C D D F := «lemma:congruencesymmetric» D F C D h20
  have h29 : EE D C D F := («lemma:congruenceflip» C D D F h28).2.1
  have h30 : LT D B D F := «lemma:lessthancongruence» D B D C D F h27 h29
  obtain ⟨M, h31⟩ := id h30
  have h32 : BE D M F := h31.1
  have h33 : EE D M D B := h31.2
  have h34 : RE D F E C := «lemma:rectanglerotate» C D F E h24
  obtain ⟨L, h35⟩ := «lemma:rectanglecut» D F E C M h34 h32
  have h36 : BE C L E := h35.1
  have h37 : RE D M L C := h35.2.1
  have h38 : RE M F E L := h35.2.2.1
  have h39 : EE C L D M := h35.2.2.2
  have h40 : RE C E Z A := «lemma:rectanglerotate» A C E Z h23
  obtain ⟨K, h41⟩ := «lemma:rectanglecut» C E Z A L h40 h36
  have h42 : BE A K Z := h41.1
  have h43 : RE C L K A := h41.2.1
  have h44 : PG D M L C := «lemma:rectangleparallelogram» D M L C h37
  have h45 : (EE D C M L) ∧ (EE D M C L) ∧ (EA M D C C L M) ∧ (EA D C L L M D) ∧ (TC M D C C L M) := «proposition:34» D M L C h44
  have h46 : EE D C M L := h45.1
  have h47 : EE M L D C := «lemma:congruencesymmetric» D C M L h46
  have h48 : EE L M C D := («lemma:congruenceflip» M L D C h47).1
  have h49 : EE C B C B := «cn:congruencereflexive» C B
  have h50 : LT C B C D := ⟨B, h12, h49⟩
  have h51 : EE C D L M := «lemma:congruencesymmetric» L M C D h48
  have h52 : LT C B L M := «lemma:lessthancongruence» C B C D L M h50 h51
  obtain ⟨H, h53⟩ := id h52
  have h54 : BE L H M := h53.1
  have h55 : EE L H C B := h53.2
  have h56 : RE L E F M := «lemma:rectanglereverse» M F E L h38
  have h57 : RE E F M L := «lemma:rectanglerotate» L E F M h56
  have h58 : RE L M F E := «lemma:rectanglereverse» E F M L h57
  obtain ⟨G, h59⟩ := «lemma:rectanglecut» L M F E H h58 h54
  have h60 : BE E G F := h59.1
  have h61 : RE L H G E := h59.2.1
  have h62 : RE H M F G := h59.2.2.1
  have h63 : PG C L K A := «lemma:rectangleparallelogram» C L K A h43
  have h64 : PG K A C L := «lemma:PGsymmetric» C L K A h63
  have h65 : PG L C D M := «lemma:PGsymmetric» D M L C h44
  have h66 : (PG K A D M) ∧ (BE K L M) := «lemma:PGstack» K A C L D M h64 h65 h11
  have h67 : PG K A D M := h66.1
  have h68 : BE K L M := h66.2
  have h69 : PG A D M K := «lemma:PGrotate» K A D M h67
  have h70 : (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (RR K A C) ∧ (CR C K L A) := h43
  have h71 : RR K A C := h70.2.2.2.1
  have h72 : NE A C := («lemma:betweennotequal» A C D h11).2.1
  have h73 : (BE A C D) ∨ (D = C) ∨ (BE A D C) := Or.inl h11
  have h74 : RA A C D := «lemma:ray4» A D C (Or.inr (Or.inr (h11))) h72
  have h75 : RR K A D := «lemma:8.3» K A C D h71 h74
  have h76 : RE A D M K := «lemma:PGrectangle» A D M K h69 h75
  have h77 : RE C L M D := «lemma:rectanglereverse» D M L C h37
  have h78 : RE L M D C := «lemma:rectanglerotate» C L M D h77
  have h79 : RE C D M L := «lemma:rectanglereverse» L M D C h78
  have h80 : RE A K L C := «lemma:rectanglereverse» C L K A h43
  have h81 : RE K L C A := «lemma:rectanglerotate» A K L C h80
  have h82 : RE A C L K := «lemma:rectanglereverse» K L C A h81
  have h83 : RE C E F D := «lemma:rectanglereverse» D F E C h34
  have h84 : (RR D C E) ∧ (RR C E F) ∧ (RR E F D) ∧ (RR F D C) ∧ (CR C F E D) := h83
  have h85 : CR C F E D := h84.2.2.2.2
  obtain ⟨i, h86⟩ := id h85
  have h87 : BE C i F := h86.1
  have h88 : BE E i D := h86.2
  have h89 : RR C E F := h84.2.1
  have h90 : NC C E F := «lemma:rightangleNC» C E F h89
  have h91 : EF C E F D C E F D := «lemma:EFreflexive» C i F E D h87 h88 h90
  have h92 : (RR D C L) ∧ (RR C L M) ∧ (RR L M D) ∧ (RR M D C) ∧ (CR C M L D) := h77
  have h93 : CR C M L D := h92.2.2.2.2
  obtain ⟨j, h94⟩ := id h93
  have h95 : BE C j M := h94.1
  have h96 : BE L j D := h94.2
  have h97 : RR C L M := h92.2.1
  have h98 : NC C L M := «lemma:rightangleNC» C L M h97
  have h99 : EF C L M D C L M D := «lemma:EFreflexive» C j M L D h95 h96 h98
  have h100 : (RR M L E) ∧ (RR L E F) ∧ (RR E F M) ∧ (RR F M L) ∧ (CR L F E M) := h56
  have h101 : CR L F E M := h100.2.2.2.2
  obtain ⟨k, h102⟩ := id h101
  have h103 : BE L k F := h102.1
  have h104 : BE E k M := h102.2
  have h105 : RR L E F := h100.2.1
  have h106 : NC L E F := «lemma:rightangleNC» L E F h105
  have h107 : EF L E F M L E F M := «lemma:EFreflexive» L k F E M h103 h104 h106
  have h108 : (RR L C D) ∧ (RR C D M) ∧ (RR D M L) ∧ (RR M L C) ∧ (CR C M D L) := h79
  have h109 : CR C M D L := h108.2.2.2.2
  obtain ⟨l, h110⟩ := id h109
  have h111 : BE C l M := h110.1
  have h112 : BE D l L := h110.2
  have h113 : RR C D M := h108.2.1
  have h114 : NC C D M := «lemma:rightangleNC» C D M h113
  have h115 : EF C D M L C D M L := «lemma:EFreflexive» C l M D L h111 h112 h114
  have h116 : (RR E L M) ∧ (RR L M F) ∧ (RR M F E) ∧ (RR F E L) ∧ (CR L F M E) := h58
  have h117 : CR L F M E := h116.2.2.2.2
  obtain ⟨m, h118⟩ := id h117
  have h119 : BE L m F := h118.1
  have h120 : BE M m E := h118.2
  have h121 : RR L M F := h116.2.1
  have h122 : NC L M F := «lemma:rightangleNC» L M F h121
  have h123 : EF L M F E L M F E := «lemma:EFreflexive» L m F M E h119 h120 h122
  have h124 : (RR E C D) ∧ (RR C D F) ∧ (RR D F E) ∧ (RR F E C) ∧ (CR C F D E) := h24
  have h125 : CR C F D E := h124.2.2.2.2
  obtain ⟨n, h126⟩ := id h125
  have h127 : BE C n F := h126.1
  have h128 : BE D n E := h126.2
  have h129 : RR C D F := h124.2.1
  have h130 : NC C D F := «lemma:rightangleNC» C D F h129
  have h131 : EF C D F E C D F E := «lemma:EFreflexive» C n F D E h127 h128 h130
  have h132 : (RR E L H) ∧ (RR L H G) ∧ (RR H G E) ∧ (RR G E L) ∧ (CR L G H E) := h61
  have h133 : CR L G H E := h132.2.2.2.2
  obtain ⟨o, h134⟩ := id h133
  have h135 : BE L o G := h134.1
  have h136 : BE H o E := h134.2
  have h137 : RR L H G := h132.2.1
  have h138 : NC L H G := «lemma:rightangleNC» L H G h137
  have h139 : EF L H G E L H G E := «lemma:EFreflexive» L o G H E h135 h136 h138
  have h140 : (RR G H M) ∧ (RR H M F) ∧ (RR M F G) ∧ (RR F G H) ∧ (CR H F M G) := h62
  have h141 : CR H F M G := h140.2.2.2.2
  obtain ⟨t, h142⟩ := id h141
  have h143 : BE H t F := h142.1
  have h144 : BE M t G := h142.2
  have h145 : RR H M F := h140.2.1
  have h146 : NC H M F := «lemma:rightangleNC» H M F h145
  have h147 : EF H M F G H M F G := «lemma:EFreflexive» H t F M G h143 h144 h146
  have h148 : (RR K A C) ∧ (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (CR A L C K) := h82
  have h149 : CR A L C K := h148.2.2.2.2
  obtain ⟨u, h150⟩ := id h149
  have h151 : BE A u L := h150.1
  have h152 : BE C u K := h150.2
  have h153 : RR A C L := h70.1
  have h154 : NC A C L := «lemma:rightangleNC» A C L h153
  have h155 : EF A C L K A C L K := «lemma:EFreflexive» A u L C K h151 h152 h154
  have h156 : (RR K A D) ∧ (RR A D M) ∧ (RR D M K) ∧ (RR M K A) ∧ (CR A M D K) := h76
  have h157 : CR A M D K := h156.2.2.2.2
  obtain ⟨v, h158⟩ := id h157
  have h159 : BE A v M := h158.1
  have h160 : BE D v K := h158.2
  have h161 : RR A D M := h156.2.1
  have h162 : NC A D M := «lemma:rightangleNC» A D M h161
  have h163 : EF A D M K A D M K := «lemma:EFreflexive» A v M D K h159 h160 h162
  have h164 : PG C E F D := «lemma:rectangleparallelogram» C E F D h83
  have h165 : PG C L M D := «lemma:rectangleparallelogram» C L M D h77
  have h166 : PG L E F M := «lemma:rectangleparallelogram» L E F M h56
  have h167 : EF C D M L C D M L := «axiom:EFsymmetric» C D M L C D M L h115
  have h168 : EF C D M L C L M D := («axiom:EFpermutation» C D M L C D M L h167).2.2.2.2.2.2
  have h169 : EF C L M D C D M L := «axiom:EFsymmetric» C D M L C L M D h168
  have h170 : EF L M F E L M F E := «axiom:EFsymmetric» L M F E L M F E h123
  have h171 : EF L M F E L E F M := («axiom:EFpermutation» L M F E L M F E h170).2.2.2.2.2.2
  have h172 : EF L E F M L M F E := «axiom:EFsymmetric» L M F E L E F M h171
  have h173 : EF C D F E C D F E := «axiom:EFsymmetric» C D F E C D F E h131
  have h174 : EF C D F E C E F D := («axiom:EFpermutation» C D F E C D F E h173).2.2.2.2.2.2
  have h175 : EF C E F D C D F E := «axiom:EFsymmetric» C D F E C E F D h174
  have h176 : TW C D M L L M F E C D F E := ⟨C, E, F, D, L, M, h164, h36, h32, h165, h166, h169, h172, h175⟩
  have h177 : PG L M F E := «lemma:rectangleparallelogram» L M F E h58
  have h178 : PG L H G E := «lemma:rectangleparallelogram» L H G E h61
  have h179 : PG H M F G := «lemma:rectangleparallelogram» H M F G h62
  have h180 : PG A C L K := «lemma:rectangleparallelogram» A C L K h82
  have h181 : PG C D M L := «lemma:rectangleparallelogram» C D M L h79
  have h182 : TW L H G E H M F G L M F E := ⟨L, M, F, E, H, G, h177, h54, h60, h178, h179, h139, h147, h170⟩
  have h183 : TW A C L K C D M L A D M K := ⟨A, D, M, K, C, L, h69, h11, h68, h180, h181, h155, h167, h163⟩
  have h184 : TW H M F G L H G E L M F E := «lemma:TWcommutative» L H G E H M F G L M F E h182
  obtain ⟨T, U, V, W, h185⟩ := «lemma:TWassociative2» C D M L L M F E C D F E H M F G L H G E h176 h184
  have h186 : TW C D M L H M F G T U V W := h185.1
  have h187 : TW T U V W L H G E C D F E := h185.2
  have h188 : TW C D M L A C L K A D M K := «lemma:TWcommutative» A C L K C D M L A D M K h183
  have h189 : EE A C C B := h2
  have h190 : EE D F D C := («lemma:congruenceflip» D F C D h20).2.2
  have h191 : EE M F B C := «lemma:differenceofparts» D M D B F C h33 h190 h32 h25
  have h192 : EE B C M F := «lemma:congruencesymmetric» M F B C h191
  have h193 : EE A C B C := («lemma:congruenceflip» A C C B h189).2.2
  have h194 : EE A C M F := «lemma:congruencetransitive» A C B C M F h193 h192
  have h195 : EE H M B D := «lemma:differenceofparts» L H C B M D h55 h48 h54 h12
  have h196 : PG H M F G := «lemma:rectangleparallelogram» H M F G h62
  have h197 : (EE H G M F) ∧ (EE H M G F) ∧ (EA M H G G F M) ∧ (EA H G F F M H) ∧ (TC M H G G F M) := «proposition:34» H M F G h196
  have h198 : EE H M G F := h197.2.1
  have h199 : EE G F H M := «lemma:congruencesymmetric» H M G F h198
  have h200 : EE F G H M := («lemma:congruenceflip» G F H M h199).2.1
  have h201 : EE B D H M := «lemma:congruencesymmetric» H M B D h195
  have h202 : EE D B H M := («lemma:congruenceflip» B D H M h201).2.1
  have h203 : EE C L D B := «lemma:congruencetransitive» C L D M D B h39 h33
  have h204 : EE C L H M := «lemma:congruencetransitive» C L D B H M h203 h202
  have h205 : EE H M F G := «lemma:congruencesymmetric» F G H M h200
  have h206 : EE C L F G := «lemma:congruencetransitive» C L H M F G h204 h205
  have h207 : RE M F G H := «lemma:rectanglerotate» H M F G h62
  have h208 : EF A C L K M F G H := «lemma:rectanglesequal» A C L K M F G H h82 h207 h194 h206
  have h209 : EF A C L K H M F G := («axiom:EFpermutation» A C L K M F G H h208).2.2.2.2.1
  have h210 : EF H M F G A C L K := «axiom:EFsymmetric» A C L K H M F G h209
  have h211 : TW C D M L H M F G A D M K := «lemma:TWsubstitution» C D M L A C L K A D M K C D M L H M F G A D M K h188 h167 h209 h163
  have h212 : EF T U V W A D M K := «lemma:TWunique» C D M L H M F G T U V W A D M K h186 h211
  have h213 : TW A D M K L H G E C D F E := «lemma:TWsubstitution» T U V W L H G E C D F E A D M K L H G E C D F E h187 h212 h139 h173
  have h214 : EE D B q r := «lemma:congruencesymmetric» q r D B h6
  have h215 : EE A D p q := «lemma:congruencesymmetric» p q A D h5
  have h216 : EE D M q r := «lemma:congruencetransitive» D M D B q r h33 h214
  have h217 : EF A D M K p q r s := «lemma:rectanglesequal» A D M K p q r s h76 h4 h215 h216
  have h218 : RE a b c d := «lemma:squarerectangle» a b c d h7
  have h219 : RE e f g h := «lemma:squarerectangle» e f g h h9
  have h220 : EE C B a b := «lemma:congruencesymmetric» a b C B h8
  have h221 : EE L H a b := «lemma:congruencetransitive» L H C B a b h55 h220
  have h222 : PG L H G E := «lemma:rectangleparallelogram» L H G E h61
  have h223 : (EE L E H G) ∧ (EE L H E G) ∧ (EA H L E E G H) ∧ (EA L E G G H L) ∧ (TC H L E E G H) := «proposition:34» L H G E h222
  have h224 : EE L E H G := h223.1
  have h225 : PG M F E L := «lemma:rectangleparallelogram» M F E L h38
  have h226 : (EE M L F E) ∧ (EE M F L E) ∧ (EA F M L L E F) ∧ (EA M L E E F M) ∧ (TC F M L L E F) := «proposition:34» M F E L h225
  have h227 : EE M F L E := h226.2.1
  have h228 : EE H G L E := «lemma:congruencesymmetric» L E H G h224
  have h229 : EE L E M F := «lemma:congruencesymmetric» M F L E h227
  have h230 : EE H G M F := «lemma:congruencetransitive» H G L E M F h228 h229
  have h231 : EE M F B C := h191
  have h232 : EE H G B C := «lemma:congruencetransitive» H G M F B C h230 h231
  have h233 : EE B C C B := («lemma:congruenceflip» C B C B h49).2.1
  have h234 : EE H G C B := «lemma:congruencetransitive» H G B C C B h232 h233
  have h235 : EE H G a b := «lemma:congruencetransitive» H G C B a b h234 h220
  have h236 : (EE a b c d) ∧ (EE a b b c) ∧ (EE a b d a) ∧ (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) := h7
  have h237 : EE a b b c := h236.2.1
  have h238 : EE H G b c := «lemma:congruencetransitive» H G a b b c h235 h237
  have h239 : EF L H G E a b c d := «lemma:rectanglesequal» L H G E a b c d h61 h218 h221 h238
  have h240 : EE C D e f := «lemma:congruencesymmetric» e f C D h10
  have h241 : (EE e f g h) ∧ (EE e f f g) ∧ (EE e f h e) ∧ (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) := h9
  have h242 : EE e f f g := h241.2.1
  have h243 : EE D F e f := «lemma:congruencetransitive» D F C D e f h20 h240
  have h244 : EE D F f g := «lemma:congruencetransitive» D F e f f g h243 h242
  have h245 : EF C D F E e f g h := «lemma:rectanglesequal» C D F E e f g h h24 h219 h240 h244
  have h246 : TW p q r s a b c d e f g h := «lemma:TWsubstitution» A D M K L H G E C D F E p q r s a b c d e f g h h213 h217 h239 h245
  exact h246

end Euclid
