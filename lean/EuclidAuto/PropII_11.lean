import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_PGflip
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_PGrotate
import EuclidAuto.L_PGstack
import EuclidAuto.L_PGsymmetric
import EuclidAuto.L_TWcancel
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_TWsubstitution
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_rectanglecut
import EuclidAuto.L_rectangleerect
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_rectanglereverse
import EuclidAuto.L_rectanglerotate
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.L_squaresequal
import EuclidAuto.Prop01
import EuclidAuto.Prop10
import EuclidAuto.Prop20
import EuclidAuto.Prop34
import EuclidAuto.Prop46
import EuclidAuto.Prop47
import EuclidAuto.PropII_6
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:II.11» (A B : 𝕄) (h1 : NE A B) :
    ∃ X U V W Y, (BE A X B) ∧ (RE X B U V) ∧ (EE B U A B) ∧ (SQ A X W Y) ∧ (EF X B U V A X W Y) := by
  obtain ⟨R, h3⟩ := «proposition:01» A B h1
  have h5 : NC A B R := (show TR A B R by bk)
  obtain ⟨D, C, h6⟩ := «proposition:46» A B R h1 h5
  have h9 : (EE A B D C) ∧ (EE A B B D) ∧ (EE A B C A) ∧ (RR C A B) ∧ (RR A B D) ∧ (RR B D C) ∧ (RR D C A) := (show SQ A B D C by bk)
  have h12 : NC C A B := «lemma:rightangleNC» C A B (by bk)
  obtain ⟨E, h15⟩ := «proposition:10» A C (by bk)
  have h18 : RR B A C := «lemma:8.2» C A B (by bk)
  have h21 : RA A C E := «lemma:ray4» A E C (Or.inl (show BE A E C by bk)) (by bk)
  have h22 : RR B A E := «lemma:8.3» B A C E h18 h21
  have h23 : RR E A B := «lemma:8.2» B A E h22
  have h24 : (LT E A E B) ∧ (LT A B E B) := «lemma:legsmallerhypotenuse» E A B h23
  have h27 : NC E A B := «lemma:rightangleNC» E A B h23
  obtain ⟨F, h29⟩ := «lemma:layoff» E A E B (by bk) (by bk)
  have h33 : LT E A E F := «lemma:lessthancongruence» E A E B E F (by bk) (by bk)
  have h34 : BE E A F := «lemma:lessthanbetween» E A F h33 (by bk)
  have h36 : TR A E B := (show NC A E B by bk)
  have h37 : TG E A A B E B := «proposition:20» A E B h36
  obtain ⟨x, h38⟩ := id h37
  have h42 : LT E F E x := «lemma:lessthancongruence2» E B E x E F (by bk) (by bk)
  have h44 : RA E A x := «lemma:ray4» E x A (Or.inr (Or.inr ((show BE E A x by bk)))) (by bk)
  have h45 : RA E F x := «lemma:ray3» E A F x (by bk) h44
  have h46 : BE E F x := «lemma:lessthanbetween» E F x h42 h45
  have h47 : BE A F x := «lemma:3.6a» E A F x h34 h46
  have h49 : LT A F A x := ⟨F, h47, (show EE A F A F by bk)⟩
  have h50 : LT A F A B := «lemma:lessthancongruence» A F A x A B h49 (by bk)
  obtain ⟨H, h51⟩ := id h50
  have h54 : RE A B D C := «lemma:squarerectangle» A B D C (by bk)
  obtain ⟨K, h55⟩ := «lemma:rectanglecut» A B D C H h54 (by bk)
  have h60 : (RR C A H) ∧ (RR A H K) ∧ (RR H K C) ∧ (RR K C A) ∧ (CR A K H C) := (show RE A H K C by bk)
  have h63 : NC A H K := «lemma:rightangleNC» A H K (by bk)
  obtain ⟨G, h67⟩ := «lemma:extension» K H A F (by bk) (by bk)
  have h70 : RR K H A := «lemma:8.2» A H K (by bk)
  have h71 : CO K H G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K H G by bk)))))
  have h74 : RR G H A := «lemma:collinearright» K H A G h70 h71 (by bk)
  have h75 : RR A H G := «lemma:8.2» G H A h74
  have h77 : BE C A F := «lemma:3.7a» C E A F (by bk) h34
  have h78 : CO C A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h77))))
  have h80 : RR F A H := «lemma:collinearright» C A H F (by bk) h78 (by bk)
  have h81 : PG A H K C := «lemma:rectangleparallelogram» A H K C (by bk)
  have h82 : PR A H K C := h81.1
  have h83 : TP A H K C := «lemma:paralleldef2B» A H K C h82
  have h84 : (NE A H) ∧ (NE K C) ∧ (¬(ME A H K C)) ∧ (SS K C A H) := h83
  have h86 : NC C A H := «lemma:rightangleNC» C A H (by bk)
  have h90 : CO A H A := Or.inr (Or.inl (show A = A by bk))
  have h91 : CO A H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h92 : OS C A H F := ⟨A, h77, h90, (show NC A H C by bk)⟩
  have h93 : OS K A H G := ⟨H, (show BE K H G by bk), h91, h63⟩
  have h94 : OS K A H F := «lemma:planeseparation» K C A H F (by bk) h92
  have h95 : OS F A H K := «lemma:oppositesidesymmetric» K A H F h94
  have h96 : OS G A H K := «lemma:oppositesidesymmetric» K A H G h93
  obtain ⟨u, h97⟩ := id h95
  obtain ⟨v, h101⟩ := id h96
  have h105 : SS F G A H := ⟨K, u, v, (show CO A H u by bk), (show CO A H v by bk), (show BE F u K by bk), (show BE G v K by bk), (show NC A H F by bk), (show NC A H G by bk)⟩
  have h107 : RE A H G F := «lemma:rectangleerect» F A H G h80 h75 (by bk) h105
  have h108 : PG A H G F := «lemma:rectangleparallelogram» A H G F h107
  have h109 : (EE A F H G) ∧ (EE A H F G) ∧ (EA H A F F G H) ∧ (EA A F G G H A) ∧ (TC H A F F G H) := «proposition:34» A H G F h108
  have h112 : EE A H H G := «lemma:congruencetransitive» A H A F H G (by bk) (by bk)
  have h114 : (RR F A H) ∧ (RR A H G) ∧ (RR H G F) ∧ (RR G F A) ∧ (CR A G H F) := h107
  have h117 : SQ A H G F := ⟨(show EE A H G F by bk), h112, (show EE A H F A by bk), h80, h75, (show RR H G F by bk), (show RR G F A by bk)⟩
  have h118 : PG G F A H := «lemma:PGsymmetric» A H G F h108
  have h119 : PG H A C K := «lemma:PGflip» A H K C h81
  have h121 : (PG G F C K) ∧ (BE G H K) := «lemma:PGstack» G F A H C K h118 h119 (by bk)
  have h124 : PG F C K G := «lemma:PGrotate» G F C K (by bk)
  have h125 : PG F A H G := «lemma:PGrotate» G F A H h118
  have h126 : PG A C K H := «lemma:PGrotate» H A C K h119
  have h129 : RA F A C := «lemma:ray4» F C A (Or.inr (Or.inr ((show BE F A C by bk)))) (by bk)
  have h130 : RR G F C := «lemma:8.3» G F A C (by bk) h129
  have h131 : RE F C K G := «lemma:PGrectangle» F C K G h124 h130
  have h132 : RE F G H A := «lemma:rectanglereverse» A H G F h107
  have h133 : RE G H A F := «lemma:rectanglerotate» F G H A h132
  have h134 : RE F A H G := «lemma:rectanglereverse» G H A F h133
  have h135 : RE H K C A := «lemma:rectanglerotate» A H K C (by bk)
  have h136 : RE A C K H := «lemma:rectanglereverse» H K C A h135
  have h137 : (RR G F A) ∧ (RR F A H) ∧ (RR A H G) ∧ (RR H G F) ∧ (CR F H A G) := h134
  obtain ⟨i, h139⟩ := (show CR F H A G by bk)
  have h143 : NC F A H := «lemma:rightangleNC» F A H (by bk)
  have h144 : EF F A H G F A H G := «lemma:EFreflexive» F i H A G (by bk) (by bk) h143
  have h145 : (RR H A C) ∧ (RR A C K) ∧ (RR C K H) ∧ (RR K H A) ∧ (CR A K C H) := h136
  obtain ⟨j, h147⟩ := (show CR A K C H by bk)
  have h151 : NC A C K := «lemma:rightangleNC» A C K (by bk)
  have h152 : EF A C K H A C K H := «lemma:EFreflexive» A j K C H (by bk) (by bk) h151
  have h153 : (RR G F C) ∧ (RR F C K) ∧ (RR C K G) ∧ (RR K G F) ∧ (CR F K C G) := h131
  obtain ⟨l, h155⟩ := (show CR F K C G by bk)
  have h159 : NC F C K := «lemma:rightangleNC» F C K (by bk)
  have h160 : EF F C K G F C K G := «lemma:EFreflexive» F l K C G (by bk) (by bk) h159
  have h161 : (RR C A H) ∧ (RR A H K) ∧ (RR H K C) ∧ (RR K C A) ∧ (CR A K H C) := (show RE A H K C by bk)
  obtain ⟨o, h163⟩ := (show CR A K H C by bk)
  have h167 : NC A H K := «lemma:rightangleNC» A H K (by bk)
  have h168 : EF A H K C A H K C := «lemma:EFreflexive» A o K H C (by bk) (by bk) h167
  have h169 : (RR K H B) ∧ (RR H B D) ∧ (RR B D K) ∧ (RR D K H) ∧ (CR H D B K) := (show RE H B D K by bk)
  obtain ⟨p, h171⟩ := (show CR H D B K by bk)
  have h175 : NC H B D := «lemma:rightangleNC» H B D (by bk)
  have h176 : EF H B D K H B D K := «lemma:EFreflexive» H p D B K (by bk) (by bk) h175
  have h177 : (RR C A B) ∧ (RR A B D) ∧ (RR B D C) ∧ (RR D C A) ∧ (CR A D B C) := h54
  obtain ⟨q, h179⟩ := (show CR A D B C by bk)
  have h183 : NC A B D := «lemma:rightangleNC» A B D (by bk)
  have h184 : EF A B D C A B D C := «lemma:EFreflexive» A q D B C (by bk) (by bk) h183
  have h185 : PG H B D K := «lemma:rectangleparallelogram» H B D K (by bk)
  have h186 : TW F A H G A C K H F C K G := ⟨F, C, K, G, A, H, h124, (show BE F A C by bk), (show BE G H K by bk), h125, h126, h144, h152, h160⟩
  have h187 : TW A H K C H B D K A B D C := ⟨A, B, D, C, H, K, (show PG A B D C by bk), (show BE A H B by bk), (show BE C K D by bk), h81, h185, h168, h176, h184⟩
  obtain ⟨f, g, h189⟩ := «proposition:46» A B E h1 (by bk)
  have h192 : OS g B A E := «lemma:oppositesideflip» g A B E (by bk)
  obtain ⟨k, h, h193⟩ := «proposition:46» A E B (by bk) (by bk)
  have h196 : OS h E A B := «lemma:oppositesideflip» h A E B (by bk)
  obtain ⟨e, d, h199⟩ := «proposition:46» B E A (by bk) (by bk)
  have h203 : OS d E B A := «lemma:oppositesideflip» d B E A (by bk)
  have h204 : TR A B E := (show NC A B E by bk)
  obtain ⟨m, n, h205⟩ := «proposition:47» A B E f g k h e d h204 h22 (by bk) h192 (by bk) h196 (by bk) h203
  have h212 : EF B m n d A B f g := «axiom:EFsymmetric» A B f g B m n d (by bk)
  have h213 : EF m E e n A E k h := «axiom:EFsymmetric» A E k h m E e n (by bk)
  have h214 : RE B E e d := «lemma:squarerectangle» B E e d (by bk)
  have h215 : RE A E k h := «lemma:squarerectangle» A E k h (by bk)
  have h216 : RE A B f g := «lemma:squarerectangle» A B f g (by bk)
  have h217 : (RR d B E) ∧ (RR B E e) ∧ (RR E e d) ∧ (RR e d B) ∧ (CR B e E d) := h214
  obtain ⟨r, h219⟩ := (show CR B e E d by bk)
  have h223 : NC B E e := «lemma:rightangleNC» B E e (by bk)
  have h224 : EF B E e d B E e d := «lemma:EFreflexive» B r e E d (by bk) (by bk) h223
  have h225 : (RR h A E) ∧ (RR A E k) ∧ (RR E k h) ∧ (RR k h A) ∧ (CR A k E h) := h215
  obtain ⟨s, h227⟩ := (show CR A k E h by bk)
  have h231 : NC A E k := «lemma:rightangleNC» A E k (by bk)
  have h232 : EF A E k h A E k h := «lemma:EFreflexive» A s k E h (by bk) (by bk) h231
  have h233 : (RR g A B) ∧ (RR A B f) ∧ (RR B f g) ∧ (RR f g A) ∧ (CR A f B g) := h216
  obtain ⟨t, h235⟩ := (show CR A f B g by bk)
  have h239 : NC A B f := «lemma:rightangleNC» A B f (by bk)
  have h240 : EF A B f g A B f g := «lemma:EFreflexive» A t f B g (by bk) (by bk) h239
  have h241 : TW A B f g A E k h B E e d := ⟨B, E, e, d, m, n, (show PG B E e d by bk), (show BE B m E by bk), (show BE d n e by bk), (show PG B m n d by bk), (show PG m E e n by bk), h212, h213, h224⟩
  have h244 : EE F C C F := «cn:equalityreverse» F C
  have h245 : EE C K A F := «lemma:congruencetransitive» C K A H A F (by bk) (by bk)
  have h247 : EE A E E A := «cn:equalityreverse» A E
  have h249 : TW F C K G A E k h B E e d := «proposition:II.6» C E A F F C K G A E k h B E e d (by bk) (by bk) h77 h131 h244 (by bk) (by bk) h247 (by bk) (by bk)
  have h250 : TW A E k h A B f g B E e d := «lemma:TWcommutative» A B f g A E k h B E e d h241
  have h251 : TW A E k h F C K G B E e d := «lemma:TWcommutative» F C K G A E k h B E e d h249
  have h252 : EF A B f g F C K G := «lemma:TWcancel» A E k h A B f g B E e d A E k h F C K G B E e d h250 h251 h232 h224
  have h254 : EF A B D C A B f g := «lemma:squaresequal» A B A B D C f g (by bk) (by bk) (by bk)
  have h255 : EF A B D C F C K G := «axiom:EFtransitive» A B D C A B f g F C K G h254 h252
  have h256 : EF F C K G A B D C := «axiom:EFsymmetric» A B D C F C K G h255
  have h257 : EF A H K C A C K H := («axiom:EFpermutation» A H K C A H K C h168).2.2.2.2.2.2
  have h258 : TW A C K H H B D K A B D C := «lemma:TWsubstitution» A H K C H B D K A B D C A C K H H B D K A B D C h187 h257 h176 h184
  have h259 : TW A C K H F A H G F C K G := «lemma:TWcommutative» F A H G A C K H F C K G h186
  have h260 : EF F A H G H B D K := «lemma:TWcancel» A C K H F A H G F C K G A C K H H B D K A B D C h259 h258 h152 h256
  have h261 : EF H B D K F A H G := «axiom:EFsymmetric» F A H G H B D K h260
  have h262 : EF H B D K A H G F := («axiom:EFpermutation» H B D K F A H G h261).1
  exact ⟨H, D, K, G, F, (show (BE A H B) ∧ (RE H B D K) ∧ (EE B D A B) ∧ (SQ A H G F) ∧ (EF H B D K A H G F) by bk)⟩

end Euclid
