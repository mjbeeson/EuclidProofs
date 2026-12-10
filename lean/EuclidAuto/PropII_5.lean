import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_3_6c
import EuclidAuto.L_8_3
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_PGrotate
import EuclidAuto.L_PGstack
import EuclidAuto.L_PGsymmetric
import EuclidAuto.L_TWassociative2
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_TWsubstitution
import EuclidAuto.L_TWunique
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_ray4
import EuclidAuto.L_rectanglecut
import EuclidAuto.L_rectangleexists
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_rectanglereverse
import EuclidAuto.L_rectanglerotate
import EuclidAuto.L_rectanglesequal
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.Prop01
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:II.5» (A C B D p q r s a b c d e f g h : 𝕄) (h1 : BE A C B) (h2 : EE A C C B) (h3 : BE C D B) (h4 : RE p q r s) (h5 : EE p q A D) (h6 : EE q r D B) (h7 : SQ a b c d) (h8 : EE a b C D) (h9 : SQ e f g h) (h10 : EE e f C B) :
    TW p q r s a b c d e f g h := by
  have h11 : BE A D B := «lemma:3.5b» A C B D h1 h3
  have h12 : BE A C D := «lemma:3.6c» A C B D h1 h3
  obtain ⟨R, h15⟩ := «proposition:01» A B (by bk)
  have h17 : NC A B R := (show TR A B R by bk)
  obtain ⟨F, Z, h18⟩ := «lemma:rectangleexists» A B C B R (by bk) (by bk) h17
  obtain ⟨E, h21⟩ := «lemma:rectanglecut» A B F Z C (by bk) h1
  have h27 : LT B D B C := ⟨D, (show BE B D C by bk), (show EE B D B D by bk)⟩
  have h30 : LT B D B F := «lemma:lessthancongruence» B D B C B F h27 (by bk)
  obtain ⟨M, h31⟩ := id h30
  have h34 : RE B F E C := «lemma:rectanglerotate» C B F E (by bk)
  obtain ⟨L, h35⟩ := «lemma:rectanglecut» B F E C M h34 (by bk)
  have h40 : RE C L M B := «lemma:rectanglereverse» B M L C (by bk)
  have h41 : RE L M B C := «lemma:rectanglerotate» C L M B h40
  have h42 : RE C B M L := «lemma:rectanglereverse» L M B C h41
  obtain ⟨H, h43⟩ := «lemma:rectanglecut» C B M L D h42 h3
  have h47 : RE C E Z A := «lemma:rectanglerotate» A C E Z (by bk)
  obtain ⟨K, h48⟩ := «lemma:rectanglecut» C E Z A L h47 (by bk)
  have h51 : RE L E F M := «lemma:rectanglereverse» M F E L (by bk)
  have h52 : RE E F M L := «lemma:rectanglerotate» L E F M h51
  have h53 : RE L M F E := «lemma:rectanglereverse» E F M L h52
  obtain ⟨G, h54⟩ := «lemma:rectanglecut» L M F E H h53 (by bk)
  have h58 : PG C L K A := «lemma:rectangleparallelogram» C L K A (by bk)
  have h59 : PG C D H L := «lemma:rectangleparallelogram» C D H L (by bk)
  have h60 : PG K A C L := «lemma:PGsymmetric» C L K A h58
  have h61 : PG H L C D := «lemma:PGsymmetric» C D H L h59
  have h62 : PG L C D H := «lemma:PGrotate» H L C D h61
  have h63 : (PG K A D H) ∧ (BE K L H) := «lemma:PGstack» K A C L D H h60 h62 h12
  have h66 : PG A D H K := «lemma:PGrotate» K A D H (by bk)
  have h67 : (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (RR K A C) ∧ (CR C K L A) := (show RE C L K A by bk)
  have h71 : RA A C D := «lemma:ray4» A D C (Or.inr (Or.inr (h12))) (by bk)
  have h72 : RR K A D := «lemma:8.3» K A C D (by bk) h71
  have h73 : RE A D H K := «lemma:PGrectangle» A D H K h66 h72
  have h74 : RE A K L C := «lemma:rectanglereverse» C L K A (by bk)
  have h75 : RE K L C A := «lemma:rectanglerotate» A K L C h74
  have h76 : RE A C L K := «lemma:rectanglereverse» K L C A h75
  have h77 : RE C E F B := «lemma:rectanglereverse» B F E C h34
  have h78 : (RR B C E) ∧ (RR C E F) ∧ (RR E F B) ∧ (RR F B C) ∧ (CR C F E B) := h77
  obtain ⟨i, h80⟩ := (show CR C F E B by bk)
  have h84 : NC C E F := «lemma:rightangleNC» C E F (by bk)
  have h85 : EF C E F B C E F B := «lemma:EFreflexive» C i F E B (by bk) (by bk) h84
  have h86 : (RR B C L) ∧ (RR C L M) ∧ (RR L M B) ∧ (RR M B C) ∧ (CR C M L B) := h40
  obtain ⟨j, h88⟩ := (show CR C M L B by bk)
  have h92 : NC C L M := «lemma:rightangleNC» C L M (by bk)
  have h93 : EF C L M B C L M B := «lemma:EFreflexive» C j M L B (by bk) (by bk) h92
  have h94 : (RR M L E) ∧ (RR L E F) ∧ (RR E F M) ∧ (RR F M L) ∧ (CR L F E M) := h51
  obtain ⟨k, h96⟩ := (show CR L F E M by bk)
  have h100 : NC L E F := «lemma:rightangleNC» L E F (by bk)
  have h101 : EF L E F M L E F M := «lemma:EFreflexive» L k F E M (by bk) (by bk) h100
  have h102 : (RR L C B) ∧ (RR C B M) ∧ (RR B M L) ∧ (RR M L C) ∧ (CR C M B L) := h42
  obtain ⟨l, h104⟩ := (show CR C M B L by bk)
  have h108 : NC C B M := «lemma:rightangleNC» C B M (by bk)
  have h109 : EF C B M L C B M L := «lemma:EFreflexive» C l M B L (by bk) (by bk) h108
  have h110 : (RR E L M) ∧ (RR L M F) ∧ (RR M F E) ∧ (RR F E L) ∧ (CR L F M E) := h53
  obtain ⟨m, h112⟩ := (show CR L F M E by bk)
  have h116 : NC L M F := «lemma:rightangleNC» L M F (by bk)
  have h117 : EF L M F E L M F E := «lemma:EFreflexive» L m F M E (by bk) (by bk) h116
  have h118 : (RR E C B) ∧ (RR C B F) ∧ (RR B F E) ∧ (RR F E C) ∧ (CR C F B E) := (show RE C B F E by bk)
  obtain ⟨n, h120⟩ := (show CR C F B E by bk)
  have h124 : NC C B F := «lemma:rightangleNC» C B F (by bk)
  have h125 : EF C B F E C B F E := «lemma:EFreflexive» C n F B E (by bk) (by bk) h124
  have h126 : (RR E L H) ∧ (RR L H G) ∧ (RR H G E) ∧ (RR G E L) ∧ (CR L G H E) := (show RE L H G E by bk)
  obtain ⟨o, h128⟩ := (show CR L G H E by bk)
  have h132 : NC L H G := «lemma:rightangleNC» L H G (by bk)
  have h133 : EF L H G E L H G E := «lemma:EFreflexive» L o G H E (by bk) (by bk) h132
  have h134 : (RR G H M) ∧ (RR H M F) ∧ (RR M F G) ∧ (RR F G H) ∧ (CR H F M G) := (show RE H M F G by bk)
  obtain ⟨t, h136⟩ := (show CR H F M G by bk)
  have h140 : NC H M F := «lemma:rightangleNC» H M F (by bk)
  have h141 : EF H M F G H M F G := «lemma:EFreflexive» H t F M G (by bk) (by bk) h140
  have h142 : (RR K A C) ∧ (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (CR A L C K) := h76
  obtain ⟨u, h144⟩ := (show CR A L C K by bk)
  have h148 : NC A C L := «lemma:rightangleNC» A C L (by bk)
  have h149 : EF A C L K A C L K := «lemma:EFreflexive» A u L C K (by bk) (by bk) h148
  have h150 : (RR L C D) ∧ (RR C D H) ∧ (RR D H L) ∧ (RR H L C) ∧ (CR C H D L) := (show RE C D H L by bk)
  obtain ⟨v, h152⟩ := (show CR C H D L by bk)
  have h156 : NC C D H := «lemma:rightangleNC» C D H (by bk)
  have h157 : EF C D H L C D H L := «lemma:EFreflexive» C v H D L (by bk) (by bk) h156
  have h158 : (RR K A D) ∧ (RR A D H) ∧ (RR D H K) ∧ (RR H K A) ∧ (CR A H D K) := h73
  obtain ⟨w, h160⟩ := (show CR A H D K by bk)
  have h164 : NC A D H := «lemma:rightangleNC» A D H (by bk)
  have h165 : EF A D H K A D H K := «lemma:EFreflexive» A w H D K (by bk) (by bk) h164
  have h166 : PG C E F B := «lemma:rectangleparallelogram» C E F B h77
  have h167 : PG C L M B := «lemma:rectangleparallelogram» C L M B h40
  have h168 : PG L E F M := «lemma:rectangleparallelogram» L E F M h51
  have h169 : PG L M F E := «lemma:rectangleparallelogram» L M F E h53
  have h170 : PG L H G E := «lemma:rectangleparallelogram» L H G E (by bk)
  have h171 : PG H M F G := «lemma:rectangleparallelogram» H M F G (by bk)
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
  have h183 : TW C B M L L M F E C B F E := ⟨C, E, F, B, L, M, h166, (show BE C L E by bk), (show BE B M F by bk), h167, h168, h176, h179, h182⟩
  have h184 : TW L H G E H M F G L M F E := ⟨L, M, F, E, H, G, h169, (show BE L H M by bk), (show BE E G F by bk), h170, h171, h133, h141, h177⟩
  have h185 : TW A C L K C D H L A D H K := ⟨A, D, H, K, C, L, h66, h12, (show BE K L H by bk), h172, h59, h149, h157, h165⟩
  have h186 : TW H M F G L H G E L M F E := «lemma:TWcommutative» L H G E H M F G L M F E h184
  obtain ⟨T, U, V, W, h187⟩ := «lemma:TWassociative2» C B M L L M F E C B F E H M F G L H G E h183 h186
  have h190 : EE C L B D := «lemma:congruencetransitive» C L B M B D (by bk) (by bk)
  have h194 : EF A C L K C B M L := «lemma:rectanglesequal» A C L K C B M L h76 h42 (by bk) (by bk)
  have h199 : EE M F D C := «lemma:differenceofparts» B M B D F C (by bk) (by bk) (by bk) (by bk)
  have h202 : (EE C L D H) ∧ (EE C D L H) ∧ (EA D C L L H D) ∧ (EA C L H H D C) ∧ (TC D C L L H D) := «proposition:34» C D H L h59
  have h205 : EE D H B M := «lemma:congruencetransitive» D H C L B M (by bk) (by bk)
  have h206 : PG C B M L := «lemma:rectangleparallelogram» C B M L h42
  have h207 : (EE C L B M) ∧ (EE C B L M) ∧ (EA B C L L M B) ∧ (EA C L M M B C) ∧ (TC B C L L M B) := «proposition:34» C B M L h206
  have h212 : EE H M D B := «lemma:differenceofparts» L H C D M B (by bk) (by bk) (by bk) (by bk)
  have h213 : (EE H G M F) ∧ (EE H M G F) ∧ (EA M H G G F M) ∧ (EA H G F F M H) ∧ (TC M H G G F M) := «proposition:34» H M F G h171
  have h217 : EE F G D B := «lemma:congruencetransitive» F G H M D B (by bk) h212
  have h219 : EE F G B M := «lemma:congruencetransitive» F G D B B M h217 (by bk)
  have h221 : EE D H F G := «lemma:congruencetransitive» D H B M F G h205 (by bk)
  have h222 : RE M F G H := «lemma:rectanglerotate» H M F G (by bk)
  have h223 : EF C D H L M F G H := «lemma:rectanglesequal» C D H L M F G H (by bk) h222 (by bk) h221
  have h224 : EF C D H L H M F G := («axiom:EFpermutation» C D H L M F G H h223).2.2.2.2.1
  have h228 : TW C B M L H M F G A D H K := «lemma:TWsubstitution» A C L K C D H L A D H K C B M L H M F G A D H K h185 h194 h224 (by bk)
  have h229 : EF T U V W A D H K := «lemma:TWunique» C B M L H M F G T U V W A D H K (by bk) h228
  have h232 : TW A D H K L H G E C B F E := «lemma:TWsubstitution» T U V W L H G E C B F E A D H K L H G E C B F E (by bk) h229 (by bk) (by bk)
  have h233 : EE D H D B := «lemma:congruencetransitive» D H F G D B h221 h217
  have h235 : EE D H q r := «lemma:congruencetransitive» D H D B q r h233 (by bk)
  have h237 : EF A D H K p q r s := «lemma:rectanglesequal» A D H K p q r s h73 h4 (by bk) h235
  have h238 : RE a b c d := «lemma:squarerectangle» a b c d h7
  have h239 : RE e f g h := «lemma:squarerectangle» e f g h h9
  have h241 : EE L H a b := «lemma:congruencetransitive» L H C D a b (by bk) (by bk)
  have h242 : (EE L E H G) ∧ (EE L H E G) ∧ (EA H L E E G H) ∧ (EA L E G G H L) ∧ (TC H L E E G H) := «proposition:34» L H G E h170
  have h244 : PG M F E L := «lemma:rectangleparallelogram» M F E L (by bk)
  have h245 : (EE M L F E) ∧ (EE M F L E) ∧ (EA F M L L E F) ∧ (EA M L E E F M) ∧ (TC F M L L E F) := «proposition:34» M F E L h244
  have h249 : EE H G M F := «lemma:congruencetransitive» H G L E M F (by bk) (by bk)
  have h250 : EE H G D C := «lemma:congruencetransitive» H G M F D C h249 h199
  have h251 : EE D C C D := «cn:equalityreverse» D C
  have h252 : EE H G C D := «lemma:congruencetransitive» H G D C C D h250 h251
  have h253 : EE H G a b := «lemma:congruencetransitive» H G C D a b h252 (by bk)
  have h254 : (EE a b c d) ∧ (EE a b b c) ∧ (EE a b d a) ∧ (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) := h7
  have h256 : EE H G b c := «lemma:congruencetransitive» H G a b b c h253 (by bk)
  have h257 : EF L H G E a b c d := «lemma:rectanglesequal» L H G E a b c d (by bk) h238 h241 h256
  have h259 : (EE e f g h) ∧ (EE e f f g) ∧ (EE e f h e) ∧ (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) := h9
  have h261 : EE B F e f := «lemma:congruencetransitive» B F C B e f (by bk) (by bk)
  have h262 : EE B F f g := «lemma:congruencetransitive» B F e f f g h261 (by bk)
  have h263 : EF C B F E e f g h := «lemma:rectanglesequal» C B F E e f g h (by bk) h239 (by bk) h262
  have h264 : TW p q r s a b c d e f g h := «lemma:TWsubstitution» A D H K L H G E C B F E p q r s a b c d e f g h h232 h237 h257 h263
  exact h264

end Euclid
