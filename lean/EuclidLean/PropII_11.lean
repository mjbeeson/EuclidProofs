import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_PGrectangle
import EuclidLean.L_PGrotate
import EuclidLean.L_PGstack
import EuclidLean.L_PGsymmetric
import EuclidLean.L_TWcancel
import EuclidLean.L_TWcommutative
import EuclidLean.L_TWsubstitution
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_oppositesideflip
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_paralleldef2B
import EuclidLean.L_planeseparation
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_rectanglecut
import EuclidLean.L_rectangleerect
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_rectanglereverse
import EuclidLean.L_rectanglerotate
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.L_squaresequal
import EuclidLean.Prop01
import EuclidLean.Prop10
import EuclidLean.Prop20
import EuclidLean.Prop34
import EuclidLean.Prop46
import EuclidLean.Prop47
import EuclidLean.PropII_6

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:II.11» (A B : 𝕄) (h1 : NE A B) :
    ∃ X U V W Y, (BE A X B) ∧ (RE X B U V) ∧ (EE B U A B) ∧ (SQ A X W Y) ∧ (EF X B U V A X W Y) := by
  have h2 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨R, h3⟩ := «proposition:01» A B h1
  have h4 : TR A B R := h3.2
  have h5 : NC A B R := h4
  obtain ⟨D, C, h6⟩ := «proposition:46» A B R h1 h5
  have h7 : SQ A B D C := h6.1
  have h8 : PG A B D C := h6.2.2
  have h9 : (EE A B D C) ∧ (EE A B B D) ∧ (EE A B C A) ∧ (RR C A B) ∧ (RR A B D) ∧ (RR B D C) ∧ (RR D C A) := h7
  have h10 : RR C A B := h9.2.2.2.1
  have h11 : EE A B B D := h9.2.1
  have h12 : NC C A B := «lemma:rightangleNC» C A B h10
  have h13 : NE C A := («lemma:NCdistinct» C A B h12).1
  have h14 : NE A C := «lemma:inequalitysymmetric» C A h13
  obtain ⟨E, h15⟩ := «proposition:10» A C h14
  have h16 : BE A E C := h15.1
  have h17 : EE E A E C := h15.2
  have h18 : RR B A C := «lemma:8.2» C A B h10
  have h19 : NE A E := («lemma:betweennotequal» A E C h16).2.1
  have h20 : (BE A E C) ∨ (E = C) ∨ (BE A C E) := Or.inl h16
  have h21 : RA A C E := «lemma:ray4» A E C (Or.inl h16) h14
  have h22 : RR B A E := «lemma:8.3» B A C E h18 h21
  have h23 : RR E A B := «lemma:8.2» B A E h22
  have h24 : (LT E A E B) ∧ (LT A B E B) := «lemma:legsmallerhypotenuse» E A B h23
  have h25 : LT E A E B := h24.1
  have h26 : NE E A := «lemma:inequalitysymmetric» A E h19
  have h27 : NC E A B := «lemma:rightangleNC» E A B h23
  have h28 : NE E B := («lemma:NCdistinct» E A B h27).2.2.1
  obtain ⟨F, h29⟩ := «lemma:layoff» E A E B h26 h28
  have h30 : RA E A F := h29.1
  have h31 : EE E F E B := h29.2
  have h32 : EE E B E F := «lemma:congruencesymmetric» E F E B h31
  have h33 : LT E A E F := «lemma:lessthancongruence» E A E B E F h25 h32
  have h34 : BE E A F := «lemma:lessthanbetween» E A F h33 h30
  have h35 : NC A E B := («lemma:NCorder» E A B h27).1
  have h36 : TR A E B := h35
  have h37 : TG E A A B E B := «proposition:20» A E B h36
  obtain ⟨x, h38⟩ := id h37
  have h39 : BE E A x := h38.1
  have h40 : EE A x A B := h38.2.1
  have h41 : LT E B E x := h38.2.2
  have h42 : LT E F E x := «lemma:lessthancongruence2» E B E x E F h41 h32
  have h43 : (BE E x A) ∨ (x = A) ∨ (BE E A x) := Or.inr (Or.inr (h39))
  have h44 : RA E A x := «lemma:ray4» E x A (Or.inr (Or.inr (h39))) h26
  have h45 : RA E F x := «lemma:ray3» E A F x h30 h44
  have h46 : BE E F x := «lemma:lessthanbetween» E F x h42 h45
  have h47 : BE A F x := «lemma:3.6a» E A F x h34 h46
  have h48 : EE A F A F := «cn:congruencereflexive» A F
  have h49 : LT A F A x := ⟨F, h47, h48⟩
  have h50 : LT A F A B := «lemma:lessthancongruence» A F A x A B h49 h40
  obtain ⟨H, h51⟩ := id h50
  have h52 : BE A H B := h51.1
  have h53 : EE A H A F := h51.2
  have h54 : RE A B D C := «lemma:squarerectangle» A B D C h7
  obtain ⟨K, h55⟩ := «lemma:rectanglecut» A B D C H h54 h52
  have h56 : BE C K D := h55.1
  have h57 : RE A H K C := h55.2.1
  have h58 : RE H B D K := h55.2.2.1
  have h59 : EE C K A H := h55.2.2.2
  have h60 : (RR C A H) ∧ (RR A H K) ∧ (RR H K C) ∧ (RR K C A) ∧ (CR A K H C) := h57
  have h61 : RR C A H := h60.1
  have h62 : RR A H K := h60.2.1
  have h63 : NC A H K := «lemma:rightangleNC» A H K h62
  have h64 : NE H K := («lemma:NCdistinct» A H K h63).2.1
  have h65 : NE K H := «lemma:inequalitysymmetric» H K h64
  have h66 : NE A F := («lemma:betweennotequal» E A F h34).1
  obtain ⟨G, h67⟩ := «lemma:extension» K H A F h65 h66
  have h68 : BE K H G := h67.1
  have h69 : EE H G A F := h67.2
  have h70 : RR K H A := «lemma:8.2» A H K h62
  have h71 : CO K H G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h68))))
  have h72 : NE H G := («lemma:betweennotequal» K H G h68).1
  have h73 : NE G H := «lemma:inequalitysymmetric» H G h72
  have h74 : RR G H A := «lemma:collinearright» K H A G h70 h71 h73
  have h75 : RR A H G := «lemma:8.2» G H A h74
  have h76 : BE C E A := «axiom:betweennesssymmetry» A E C h16
  have h77 : BE C A F := «lemma:3.7a» C E A F h76 h34
  have h78 : CO C A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h77))))
  have h79 : NE F A := «lemma:inequalitysymmetric» A F h66
  have h80 : RR F A H := «lemma:collinearright» C A H F h61 h78 h79
  have h81 : PG A H K C := «lemma:rectangleparallelogram» A H K C h57
  have h82 : PR A H K C := h81.1
  have h83 : TP A H K C := «lemma:paralleldef2B» A H K C h82
  have h84 : (NE A H) ∧ (NE K C) ∧ (¬(ME A H K C)) ∧ (SS K C A H) := h83
  have h85 : SS K C A H := h84.2.2.2
  have h86 : NC C A H := «lemma:rightangleNC» C A H h61
  have h87 : NC A H C := («lemma:NCorder» C A H h86).2.1
  have h88 : A = A := «cn:equalityreflexive» A
  have h89 : H = H := «cn:equalityreflexive» H
  have h90 : CO A H A := Or.inr (Or.inl h88)
  have h91 : CO A H H := Or.inr (Or.inr (Or.inl h89))
  have h92 : OS C A H F := ⟨A, h77, h90, h87⟩
  have h93 : OS K A H G := ⟨H, h68, h91, h63⟩
  have h94 : OS K A H F := «lemma:planeseparation» K C A H F h85 h92
  have h95 : OS F A H K := «lemma:oppositesidesymmetric» K A H F h94
  have h96 : OS G A H K := «lemma:oppositesidesymmetric» K A H G h93
  obtain ⟨u, h97⟩ := id h95
  have h98 : BE F u K := h97.1
  have h99 : CO A H u := h97.2.1
  have h100 : NC A H F := h97.2.2
  obtain ⟨v, h101⟩ := id h96
  have h102 : BE G v K := h101.1
  have h103 : CO A H v := h101.2.1
  have h104 : NC A H G := h101.2.2
  have h105 : SS F G A H := ⟨K, u, v, h99, h103, h98, h102, h100, h104⟩
  have h106 : EE A F H G := «lemma:congruencesymmetric» H G A F h69
  have h107 : RE A H G F := «lemma:rectangleerect» F A H G h80 h75 h106 h105
  have h108 : PG A H G F := «lemma:rectangleparallelogram» A H G F h107
  have h109 : (EE A F H G) ∧ (EE A H F G) ∧ (EA H A F F G H) ∧ (EA A F G G H A) ∧ (TC H A F F G H) := «proposition:34» A H G F h108
  have h110 : EE A H F G := h109.2.1
  have h111 : EE A H G F := («lemma:congruenceflip» A H F G h110).2.2
  have h112 : EE A H H G := «lemma:congruencetransitive» A H A F H G h53 h106
  have h113 : EE A H F A := («lemma:congruenceflip» A H A F h53).2.2
  have h114 : (RR F A H) ∧ (RR A H G) ∧ (RR H G F) ∧ (RR G F A) ∧ (CR A G H F) := h107
  have h115 : RR H G F := h114.2.2.1
  have h116 : RR G F A := h114.2.2.2.1
  have h117 : SQ A H G F := ⟨h111, h112, h113, h80, h75, h115, h116⟩
  have h118 : PG G F A H := «lemma:PGsymmetric» A H G F h108
  have h119 : PG H A C K := «lemma:PGflip» A H K C h81
  have h120 : BE F A C := «axiom:betweennesssymmetry» C A F h77
  have h121 : (PG G F C K) ∧ (BE G H K) := «lemma:PGstack» G F A H C K h118 h119 h120
  have h122 : PG G F C K := h121.1
  have h123 : BE G H K := h121.2
  have h124 : PG F C K G := «lemma:PGrotate» G F C K h122
  have h125 : PG F A H G := «lemma:PGrotate» G F A H h118
  have h126 : PG A C K H := «lemma:PGrotate» H A C K h119
  have h127 : (BE F C A) ∨ (A = C) ∨ (BE F A C) := Or.inr (Or.inr (h120))
  have h128 : NE F C := («lemma:betweennotequal» F A C h120).2.2
  have h129 : RA F A C := «lemma:ray4» F C A (Or.inr (Or.inr (h120))) h79
  have h130 : RR G F C := «lemma:8.3» G F A C h116 h129
  have h131 : RE F C K G := «lemma:PGrectangle» F C K G h124 h130
  have h132 : RE F G H A := «lemma:rectanglereverse» A H G F h107
  have h133 : RE G H A F := «lemma:rectanglerotate» F G H A h132
  have h134 : RE F A H G := «lemma:rectanglereverse» G H A F h133
  have h135 : RE H K C A := «lemma:rectanglerotate» A H K C h57
  have h136 : RE A C K H := «lemma:rectanglereverse» H K C A h135
  have h137 : (RR G F A) ∧ (RR F A H) ∧ (RR A H G) ∧ (RR H G F) ∧ (CR F H A G) := h134
  have h138 : CR F H A G := h137.2.2.2.2
  obtain ⟨i, h139⟩ := id h138
  have h140 : BE F i H := h139.1
  have h141 : BE A i G := h139.2
  have h142 : RR F A H := h80
  have h143 : NC F A H := «lemma:rightangleNC» F A H h142
  have h144 : EF F A H G F A H G := «lemma:EFreflexive» F i H A G h140 h141 h143
  have h145 : (RR H A C) ∧ (RR A C K) ∧ (RR C K H) ∧ (RR K H A) ∧ (CR A K C H) := h136
  have h146 : CR A K C H := h145.2.2.2.2
  obtain ⟨j, h147⟩ := id h146
  have h148 : BE A j K := h147.1
  have h149 : BE C j H := h147.2
  have h150 : RR A C K := h145.2.1
  have h151 : NC A C K := «lemma:rightangleNC» A C K h150
  have h152 : EF A C K H A C K H := «lemma:EFreflexive» A j K C H h148 h149 h151
  have h153 : (RR G F C) ∧ (RR F C K) ∧ (RR C K G) ∧ (RR K G F) ∧ (CR F K C G) := h131
  have h154 : CR F K C G := h153.2.2.2.2
  obtain ⟨l, h155⟩ := id h154
  have h156 : BE F l K := h155.1
  have h157 : BE C l G := h155.2
  have h158 : RR F C K := h153.2.1
  have h159 : NC F C K := «lemma:rightangleNC» F C K h158
  have h160 : EF F C K G F C K G := «lemma:EFreflexive» F l K C G h156 h157 h159
  have h161 : (RR C A H) ∧ (RR A H K) ∧ (RR H K C) ∧ (RR K C A) ∧ (CR A K H C) := h57
  have h162 : CR A K H C := h60.2.2.2.2
  obtain ⟨o, h163⟩ := id h162
  have h164 : BE A o K := h163.1
  have h165 : BE H o C := h163.2
  have h166 : RR A H K := h60.2.1
  have h167 : NC A H K := «lemma:rightangleNC» A H K h166
  have h168 : EF A H K C A H K C := «lemma:EFreflexive» A o K H C h164 h165 h167
  have h169 : (RR K H B) ∧ (RR H B D) ∧ (RR B D K) ∧ (RR D K H) ∧ (CR H D B K) := h58
  have h170 : CR H D B K := h169.2.2.2.2
  obtain ⟨p, h171⟩ := id h170
  have h172 : BE H p D := h171.1
  have h173 : BE B p K := h171.2
  have h174 : RR H B D := h169.2.1
  have h175 : NC H B D := «lemma:rightangleNC» H B D h174
  have h176 : EF H B D K H B D K := «lemma:EFreflexive» H p D B K h172 h173 h175
  have h177 : (RR C A B) ∧ (RR A B D) ∧ (RR B D C) ∧ (RR D C A) ∧ (CR A D B C) := h54
  have h178 : CR A D B C := h177.2.2.2.2
  obtain ⟨q, h179⟩ := id h178
  have h180 : BE A q D := h179.1
  have h181 : BE B q C := h179.2
  have h182 : RR A B D := h9.2.2.2.2.1
  have h183 : NC A B D := «lemma:rightangleNC» A B D h182
  have h184 : EF A B D C A B D C := «lemma:EFreflexive» A q D B C h180 h181 h183
  have h185 : PG H B D K := «lemma:rectangleparallelogram» H B D K h58
  have h186 : TW F A H G A C K H F C K G := ⟨F, C, K, G, A, H, h124, h120, h123, h125, h126, h144, h152, h160⟩
  have h187 : TW A H K C H B D K A B D C := ⟨A, B, D, C, H, K, h8, h52, h56, h81, h185, h168, h176, h184⟩
  have h188 : NC A B E := («lemma:NCorder» E A B h27).2.1
  obtain ⟨f, g, h189⟩ := «proposition:46» A B E h1 h188
  have h190 : SQ A B f g := h189.1
  have h191 : OS g A B E := h189.2.1
  have h192 : OS g B A E := «lemma:oppositesideflip» g A B E h191
  obtain ⟨k, h, h193⟩ := «proposition:46» A E B h19 h35
  have h194 : SQ A E k h := h193.1
  have h195 : OS h A E B := h193.2.1
  have h196 : OS h E A B := «lemma:oppositesideflip» h A E B h195
  have h197 : NC B E A := («lemma:NCorder» A B E h188).2.1
  have h198 : NE B E := («lemma:NCdistinct» B E A h197).1
  obtain ⟨e, d, h199⟩ := «proposition:46» B E A h198 h197
  have h200 : SQ B E e d := h199.1
  have h201 : PG B E e d := h199.2.2
  have h202 : OS d B E A := h199.2.1
  have h203 : OS d E B A := «lemma:oppositesideflip» d B E A h202
  have h204 : TR A B E := h188
  obtain ⟨m, n, h205⟩ := «proposition:47» A B E f g k h e d h204 h22 h190 h192 h194 h196 h200 h203
  have h206 : PG B m n d := h205.1
  have h207 : BE B m E := h205.2.1
  have h208 : PG m E e n := h205.2.2.1
  have h209 : BE d n e := h205.2.2.2.1
  have h210 : EF A B f g B m n d := h205.2.2.2.2.1
  have h211 : EF A E k h m E e n := h205.2.2.2.2.2
  have h212 : EF B m n d A B f g := «axiom:EFsymmetric» A B f g B m n d h210
  have h213 : EF m E e n A E k h := «axiom:EFsymmetric» A E k h m E e n h211
  have h214 : RE B E e d := «lemma:squarerectangle» B E e d h200
  have h215 : RE A E k h := «lemma:squarerectangle» A E k h h194
  have h216 : RE A B f g := «lemma:squarerectangle» A B f g h190
  have h217 : (RR d B E) ∧ (RR B E e) ∧ (RR E e d) ∧ (RR e d B) ∧ (CR B e E d) := h214
  have h218 : CR B e E d := h217.2.2.2.2
  obtain ⟨r, h219⟩ := id h218
  have h220 : BE B r e := h219.1
  have h221 : BE E r d := h219.2
  have h222 : RR B E e := h217.2.1
  have h223 : NC B E e := «lemma:rightangleNC» B E e h222
  have h224 : EF B E e d B E e d := «lemma:EFreflexive» B r e E d h220 h221 h223
  have h225 : (RR h A E) ∧ (RR A E k) ∧ (RR E k h) ∧ (RR k h A) ∧ (CR A k E h) := h215
  have h226 : CR A k E h := h225.2.2.2.2
  obtain ⟨s, h227⟩ := id h226
  have h228 : BE A s k := h227.1
  have h229 : BE E s h := h227.2
  have h230 : RR A E k := h225.2.1
  have h231 : NC A E k := «lemma:rightangleNC» A E k h230
  have h232 : EF A E k h A E k h := «lemma:EFreflexive» A s k E h h228 h229 h231
  have h233 : (RR g A B) ∧ (RR A B f) ∧ (RR B f g) ∧ (RR f g A) ∧ (CR A f B g) := h216
  have h234 : CR A f B g := h233.2.2.2.2
  obtain ⟨t, h235⟩ := id h234
  have h236 : BE A t f := h235.1
  have h237 : BE B t g := h235.2
  have h238 : RR A B f := h233.2.1
  have h239 : NC A B f := «lemma:rightangleNC» A B f h238
  have h240 : EF A B f g A B f g := «lemma:EFreflexive» A t f B g h236 h237 h239
  have h241 : TW A B f g A E k h B E e d := ⟨B, E, e, d, m, n, h201, h207, h209, h206, h208, h212, h213, h224⟩
  have h242 : EE E C E A := «lemma:congruencesymmetric» E A E C h17
  have h243 : EE C E E A := («lemma:congruenceflip» E C E A h242).2.1
  have h244 : EE F C C F := «cn:equalityreverse» F C
  have h245 : EE C K A F := «lemma:congruencetransitive» C K A H A F h59 h53
  have h246 : EE C K F A := («lemma:congruenceflip» C K A F h245).2.2
  have h247 : EE A E E A := «cn:equalityreverse» A E
  have h248 : EE B E E F := («lemma:congruenceflip» E B E F h32).2.1
  have h249 : TW F C K G A E k h B E e d := «proposition:II.6» C E A F F C K G A E k h B E e d h76 h243 h77 h131 h244 h246 h194 h247 h200 h248
  have h250 : TW A E k h A B f g B E e d := «lemma:TWcommutative» A B f g A E k h B E e d h241
  have h251 : TW A E k h F C K G B E e d := «lemma:TWcommutative» F C K G A E k h B E e d h249
  have h252 : EF A B f g F C K G := «lemma:TWcancel» A E k h A B f g B E e d A E k h F C K G B E e d h250 h251 h232 h224
  have h253 : EE A B A B := «cn:congruencereflexive» A B
  have h254 : EF A B D C A B f g := «lemma:squaresequal» A B A B D C f g h253 h7 h190
  have h255 : EF A B D C F C K G := «axiom:EFtransitive» A B D C A B f g F C K G h254 h252
  have h256 : EF F C K G A B D C := «axiom:EFsymmetric» A B D C F C K G h255
  have h257 : EF A H K C A C K H := («axiom:EFpermutation» A H K C A H K C h168).2.2.2.2.2.2
  have h258 : TW A C K H H B D K A B D C := «lemma:TWsubstitution» A H K C H B D K A B D C A C K H H B D K A B D C h187 h257 h176 h184
  have h259 : TW A C K H F A H G F C K G := «lemma:TWcommutative» F A H G A C K H F C K G h186
  have h260 : EF F A H G H B D K := «lemma:TWcancel» A C K H F A H G F C K G A C K H H B D K A B D C h259 h258 h152 h256
  have h261 : EF H B D K F A H G := «axiom:EFsymmetric» F A H G H B D K h260
  have h262 : EF H B D K A H G F := («axiom:EFpermutation» H B D K F A H G h261).1
  have h263 : EE B D A B := «lemma:congruencesymmetric» A B B D h11
  have h264 : (BE A H B) ∧ (RE H B D K) ∧ (EE B D A B) ∧ (SQ A H G F) ∧ (EF H B D K A H G F) := ⟨h52, h58, h263, h117, h262⟩
  exact ⟨H, D, K, G, F, h264⟩

end Euclid
