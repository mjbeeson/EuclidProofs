import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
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

theorem «proposition:II.6» (A C B D p q r s a b c d e f g h : 𝕄) (h1 : BE A C B) (h2 : EE A C C B) (h3 : BE A B D) (h4 : RE p q r s) (h5 : EE p q A D) (h6 : EE q r D B) (h7 : SQ a b c d) (h8 : EE a b C B) (h9 : SQ e f g h) (h10 : EE e f C D) :
    TW p q r s a b c d e f g h := by
  have h11 : BE A C D := «lemma:3.6b» A C B D h1 h3
  have h12 : BE C B D := «lemma:3.6a» A C B D h1 h3
  obtain ⟨R, h15⟩ := «proposition:01» A D (by bk)
  have h17 : NC A D R := (show TR A D R by bk)
  obtain ⟨F, Z, h18⟩ := «lemma:rectangleexists» A D C D R (by bk) (by bk) h17
  obtain ⟨E, h21⟩ := «lemma:rectanglecut» A D F Z C (by bk) h11
  have h27 : LT D B D C := ⟨B, (show BE D B C by bk), (show EE D B D B by bk)⟩
  have h30 : LT D B D F := «lemma:lessthancongruence» D B D C D F h27 (by bk)
  obtain ⟨M, h31⟩ := id h30
  have h34 : RE D F E C := «lemma:rectanglerotate» C D F E (by bk)
  obtain ⟨L, h35⟩ := «lemma:rectanglecut» D F E C M h34 (by bk)
  have h40 : RE C E Z A := «lemma:rectanglerotate» A C E Z (by bk)
  obtain ⟨K, h41⟩ := «lemma:rectanglecut» C E Z A L h40 (by bk)
  have h44 : PG D M L C := «lemma:rectangleparallelogram» D M L C (by bk)
  have h45 : (EE D C M L) ∧ (EE D M C L) ∧ (EA M D C C L M) ∧ (EA D C L L M D) ∧ (TC M D C C L M) := «proposition:34» D M L C h44
  have h50 : LT C B C D := ⟨B, h12, (show EE C B C B by bk)⟩
  have h52 : LT C B L M := «lemma:lessthancongruence» C B C D L M h50 (by bk)
  obtain ⟨H, h53⟩ := id h52
  have h56 : RE L E F M := «lemma:rectanglereverse» M F E L (by bk)
  have h57 : RE E F M L := «lemma:rectanglerotate» L E F M h56
  have h58 : RE L M F E := «lemma:rectanglereverse» E F M L h57
  obtain ⟨G, h59⟩ := «lemma:rectanglecut» L M F E H h58 (by bk)
  have h63 : PG C L K A := «lemma:rectangleparallelogram» C L K A (by bk)
  have h64 : PG K A C L := «lemma:PGsymmetric» C L K A h63
  have h65 : PG L C D M := «lemma:PGsymmetric» D M L C h44
  have h66 : (PG K A D M) ∧ (BE K L M) := «lemma:PGstack» K A C L D M h64 h65 h11
  have h69 : PG A D M K := «lemma:PGrotate» K A D M (by bk)
  have h70 : (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (RR K A C) ∧ (CR C K L A) := (show RE C L K A by bk)
  have h74 : RA A C D := «lemma:ray4» A D C (Or.inr (Or.inr (h11))) (by bk)
  have h75 : RR K A D := «lemma:8.3» K A C D (by bk) h74
  have h76 : RE A D M K := «lemma:PGrectangle» A D M K h69 h75
  have h77 : RE C L M D := «lemma:rectanglereverse» D M L C (by bk)
  have h78 : RE L M D C := «lemma:rectanglerotate» C L M D h77
  have h79 : RE C D M L := «lemma:rectanglereverse» L M D C h78
  have h80 : RE A K L C := «lemma:rectanglereverse» C L K A (by bk)
  have h81 : RE K L C A := «lemma:rectanglerotate» A K L C h80
  have h82 : RE A C L K := «lemma:rectanglereverse» K L C A h81
  have h83 : RE C E F D := «lemma:rectanglereverse» D F E C h34
  have h84 : (RR D C E) ∧ (RR C E F) ∧ (RR E F D) ∧ (RR F D C) ∧ (CR C F E D) := h83
  obtain ⟨i, h86⟩ := (show CR C F E D by bk)
  have h90 : NC C E F := «lemma:rightangleNC» C E F (by bk)
  have h91 : EF C E F D C E F D := «lemma:EFreflexive» C i F E D (by bk) (by bk) h90
  have h92 : (RR D C L) ∧ (RR C L M) ∧ (RR L M D) ∧ (RR M D C) ∧ (CR C M L D) := h77
  obtain ⟨j, h94⟩ := (show CR C M L D by bk)
  have h98 : NC C L M := «lemma:rightangleNC» C L M (by bk)
  have h99 : EF C L M D C L M D := «lemma:EFreflexive» C j M L D (by bk) (by bk) h98
  have h100 : (RR M L E) ∧ (RR L E F) ∧ (RR E F M) ∧ (RR F M L) ∧ (CR L F E M) := h56
  obtain ⟨k, h102⟩ := (show CR L F E M by bk)
  have h106 : NC L E F := «lemma:rightangleNC» L E F (by bk)
  have h107 : EF L E F M L E F M := «lemma:EFreflexive» L k F E M (by bk) (by bk) h106
  have h108 : (RR L C D) ∧ (RR C D M) ∧ (RR D M L) ∧ (RR M L C) ∧ (CR C M D L) := h79
  obtain ⟨l, h110⟩ := (show CR C M D L by bk)
  have h114 : NC C D M := «lemma:rightangleNC» C D M (by bk)
  have h115 : EF C D M L C D M L := «lemma:EFreflexive» C l M D L (by bk) (by bk) h114
  have h116 : (RR E L M) ∧ (RR L M F) ∧ (RR M F E) ∧ (RR F E L) ∧ (CR L F M E) := h58
  obtain ⟨m, h118⟩ := (show CR L F M E by bk)
  have h122 : NC L M F := «lemma:rightangleNC» L M F (by bk)
  have h123 : EF L M F E L M F E := «lemma:EFreflexive» L m F M E (by bk) (by bk) h122
  have h124 : (RR E C D) ∧ (RR C D F) ∧ (RR D F E) ∧ (RR F E C) ∧ (CR C F D E) := (show RE C D F E by bk)
  obtain ⟨n, h126⟩ := (show CR C F D E by bk)
  have h130 : NC C D F := «lemma:rightangleNC» C D F (by bk)
  have h131 : EF C D F E C D F E := «lemma:EFreflexive» C n F D E (by bk) (by bk) h130
  have h132 : (RR E L H) ∧ (RR L H G) ∧ (RR H G E) ∧ (RR G E L) ∧ (CR L G H E) := (show RE L H G E by bk)
  obtain ⟨o, h134⟩ := (show CR L G H E by bk)
  have h138 : NC L H G := «lemma:rightangleNC» L H G (by bk)
  have h139 : EF L H G E L H G E := «lemma:EFreflexive» L o G H E (by bk) (by bk) h138
  have h140 : (RR G H M) ∧ (RR H M F) ∧ (RR M F G) ∧ (RR F G H) ∧ (CR H F M G) := (show RE H M F G by bk)
  obtain ⟨t, h142⟩ := (show CR H F M G by bk)
  have h146 : NC H M F := «lemma:rightangleNC» H M F (by bk)
  have h147 : EF H M F G H M F G := «lemma:EFreflexive» H t F M G (by bk) (by bk) h146
  have h148 : (RR K A C) ∧ (RR A C L) ∧ (RR C L K) ∧ (RR L K A) ∧ (CR A L C K) := h82
  obtain ⟨u, h150⟩ := (show CR A L C K by bk)
  have h154 : NC A C L := «lemma:rightangleNC» A C L (by bk)
  have h155 : EF A C L K A C L K := «lemma:EFreflexive» A u L C K (by bk) (by bk) h154
  have h156 : (RR K A D) ∧ (RR A D M) ∧ (RR D M K) ∧ (RR M K A) ∧ (CR A M D K) := h76
  obtain ⟨v, h158⟩ := (show CR A M D K by bk)
  have h162 : NC A D M := «lemma:rightangleNC» A D M (by bk)
  have h163 : EF A D M K A D M K := «lemma:EFreflexive» A v M D K (by bk) (by bk) h162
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
  have h176 : TW C D M L L M F E C D F E := ⟨C, E, F, D, L, M, h164, (show BE C L E by bk), (show BE D M F by bk), h165, h166, h169, h172, h175⟩
  have h177 : PG L M F E := «lemma:rectangleparallelogram» L M F E h58
  have h178 : PG L H G E := «lemma:rectangleparallelogram» L H G E (by bk)
  have h179 : PG H M F G := «lemma:rectangleparallelogram» H M F G (by bk)
  have h180 : PG A C L K := «lemma:rectangleparallelogram» A C L K h82
  have h181 : PG C D M L := «lemma:rectangleparallelogram» C D M L h79
  have h182 : TW L H G E H M F G L M F E := ⟨L, M, F, E, H, G, h177, (show BE L H M by bk), (show BE E G F by bk), h178, h179, h139, h147, h170⟩
  have h183 : TW A C L K C D M L A D M K := ⟨A, D, M, K, C, L, h69, h11, (show BE K L M by bk), h180, h181, h155, h167, h163⟩
  have h184 : TW H M F G L H G E L M F E := «lemma:TWcommutative» L H G E H M F G L M F E h182
  obtain ⟨T, U, V, W, h185⟩ := «lemma:TWassociative2» C D M L L M F E C D F E H M F G L H G E h176 h184
  have h188 : TW C D M L A C L K A D M K := «lemma:TWcommutative» A C L K C D M L A D M K h183
  have h191 : EE M F B C := «lemma:differenceofparts» D M D B F C (by bk) (by bk) (by bk) (by bk)
  have h194 : EE A C M F := «lemma:congruencetransitive» A C B C M F (by bk) (by bk)
  have h195 : EE H M B D := «lemma:differenceofparts» L H C B M D (by bk) (by bk) (by bk) h12
  have h196 : PG H M F G := «lemma:rectangleparallelogram» H M F G (by bk)
  have h197 : (EE H G M F) ∧ (EE H M G F) ∧ (EA M H G G F M) ∧ (EA H G F F M H) ∧ (TC M H G G F M) := «proposition:34» H M F G h196
  have h203 : EE C L D B := «lemma:congruencetransitive» C L D M D B (by bk) (by bk)
  have h204 : EE C L H M := «lemma:congruencetransitive» C L D B H M h203 (by bk)
  have h206 : EE C L F G := «lemma:congruencetransitive» C L H M F G h204 (by bk)
  have h207 : RE M F G H := «lemma:rectanglerotate» H M F G (by bk)
  have h208 : EF A C L K M F G H := «lemma:rectanglesequal» A C L K M F G H h82 h207 h194 h206
  have h209 : EF A C L K H M F G := («axiom:EFpermutation» A C L K M F G H h208).2.2.2.2.1
  have h210 : EF H M F G A C L K := «axiom:EFsymmetric» A C L K H M F G h209
  have h211 : TW C D M L H M F G A D M K := «lemma:TWsubstitution» C D M L A C L K A D M K C D M L H M F G A D M K h188 h167 h209 h163
  have h212 : EF T U V W A D M K := «lemma:TWunique» C D M L H M F G T U V W A D M K (by bk) h211
  have h213 : TW A D M K L H G E C D F E := «lemma:TWsubstitution» T U V W L H G E C D F E A D M K L H G E C D F E (by bk) h212 h139 h173
  have h216 : EE D M q r := «lemma:congruencetransitive» D M D B q r (by bk) (by bk)
  have h217 : EF A D M K p q r s := «lemma:rectanglesequal» A D M K p q r s h76 h4 (by bk) h216
  have h218 : RE a b c d := «lemma:squarerectangle» a b c d h7
  have h219 : RE e f g h := «lemma:squarerectangle» e f g h h9
  have h221 : EE L H a b := «lemma:congruencetransitive» L H C B a b (by bk) (by bk)
  have h222 : PG L H G E := «lemma:rectangleparallelogram» L H G E (by bk)
  have h223 : (EE L E H G) ∧ (EE L H E G) ∧ (EA H L E E G H) ∧ (EA L E G G H L) ∧ (TC H L E E G H) := «proposition:34» L H G E h222
  have h225 : PG M F E L := «lemma:rectangleparallelogram» M F E L (by bk)
  have h226 : (EE M L F E) ∧ (EE M F L E) ∧ (EA F M L L E F) ∧ (EA M L E E F M) ∧ (TC F M L L E F) := «proposition:34» M F E L h225
  have h230 : EE H G M F := «lemma:congruencetransitive» H G L E M F (by bk) (by bk)
  have h232 : EE H G B C := «lemma:congruencetransitive» H G M F B C h230 (by bk)
  have h234 : EE H G C B := «lemma:congruencetransitive» H G B C C B h232 (by bk)
  have h235 : EE H G a b := «lemma:congruencetransitive» H G C B a b h234 (by bk)
  have h236 : (EE a b c d) ∧ (EE a b b c) ∧ (EE a b d a) ∧ (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) := h7
  have h238 : EE H G b c := «lemma:congruencetransitive» H G a b b c h235 (by bk)
  have h239 : EF L H G E a b c d := «lemma:rectanglesequal» L H G E a b c d (by bk) h218 h221 h238
  have h241 : (EE e f g h) ∧ (EE e f f g) ∧ (EE e f h e) ∧ (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) := h9
  have h243 : EE D F e f := «lemma:congruencetransitive» D F C D e f (by bk) (by bk)
  have h244 : EE D F f g := «lemma:congruencetransitive» D F e f f g h243 (by bk)
  have h245 : EF C D F E e f g h := «lemma:rectanglesequal» C D F E e f g h (by bk) h219 (by bk) h244
  have h246 : TW p q r s a b c d e f g h := «lemma:TWsubstitution» A D M K L H G E C D F E p q r s a b c d e f g h h213 h217 h239 h245
  exact h246

end Euclid
