import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGadd
import EuclidAuto.L_PGrotate
import EuclidAuto.L_PGstack
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_ray4
import EuclidAuto.Prop13
import EuclidAuto.Prop14
import EuclidAuto.Prop45B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWassociative2» (A B C D P Q R S e f g h a b c d E F G H : 𝕄) (h1 : TW A B C D P Q R S e f g h) (h2 : TW a b c d E F G H P Q R S) :
    ∃ X Y Z U, (TW A B C D a b c d X Y Z U) ∧ (TW X Y Z U E F G H e f g h) := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h21 : PR K I J N := (show PG K I J N by bk).1
  have h22 : NC K I J := («lemma:parallelNC» K I J N h21).1
  have h23 : PR t x y w := (show PG t x y w by bk).1
  have h24 : NC t x w := («lemma:parallelNC» t x y w h23).2.2.2
  have h25 : NC x y w := («lemma:parallelNC» t x y w h23).2.2.1
  obtain ⟨o, h27⟩ := «lemma:diagonalsbisect» t x y w (by bk)
  have h30 : (BE t o y) ∧ (EE t o o y) := (show MI t o y by bk)
  have h32 : (BE x o w) ∧ (EE x o o w) := (show MI x o w by bk)
  obtain ⟨W, h35⟩ := «lemma:extension» K I K I (by bk) (by bk)
  have h39 : CO I K I := Or.inr (Or.inl (show I = I by bk))
  have h40 : CO K I W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K I W by bk)))))
  have h43 : NC I W J := «lemma:NChelper» I K J I W (by bk) h39 (by bk) (by bk)
  obtain ⟨O, T, h46⟩ := «proposition:45B» J I W t x w y o J I K (by bk) h24 (by bk) (by bk) (by bk) (by bk)
  have h51 : RT W I J J I K := «proposition:13» K I W J (by bk) (by bk)
  have h52 : RT J I K W I J := «lemma:RTsymmetric» W I J J I K h51
  have h54 : RT K I J W I J := «lemma:RTcongruence» J I K W I J K I J h52 (by bk)
  have h55 : RT W I J K I J := «lemma:RTsymmetric» K I J W I J h54
  have h59 : EA W I J J I O := «lemma:equalanglestransitive» W I J J I W J I O (by bk) (by bk)
  have h60 : RT J I O K I J := «lemma:RTcongruence» W I J K I J J I O h55 h59
  have h61 : RT K I J J I O := «lemma:RTsymmetric» J I O K I J h60
  have h66 : RA I J J := «lemma:ray4» I J J (Or.inr (Or.inl (show J = J by bk))) (by bk)
  have h67 : (SU K I J J O) ∧ (BE K I O) := «proposition:14» K I J J O h61 h66 (by bk)
  have h69 : PG I J N K := «lemma:PGrotate» K I J N (by bk)
  have h70 : PG J N K I := «lemma:PGrotate» I J N K h69
  have h71 : PG N K I J := «lemma:PGrotate» J N K I h70
  have h72 : (PG N K O T) ∧ (BE N J T) := «lemma:PGstack» N K I J O T h71 (by bk) (by bk)
  have h75 : PG K O T N := «lemma:PGrotate» N K O T (by bk)
  have h76 : PR K O T N := h75.1
  have h77 : NC K O T := («lemma:parallelNC» K O T N h76).1
  have h78 : PR x u v y := (show PG x u v y by bk).1
  have h79 : NC x u y := («lemma:parallelNC» x u v y h78).2.2.2
  have h80 : NC u v y := («lemma:parallelNC» x u v y h78).2.2.1
  obtain ⟨i, h82⟩ := «lemma:diagonalsbisect» x u v y (by bk)
  have h85 : (BE x i v) ∧ (EE x i i v) := (show MI x i v by bk)
  have h87 : (BE u i y) ∧ (EE u i i y) := (show MI u i y by bk)
  obtain ⟨V, h90⟩ := «lemma:extension» K O K O (by bk) (by bk)
  have h94 : CO O K O := Or.inr (Or.inl (show O = O by bk))
  have h95 : CO K O V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K O V by bk)))))
  have h98 : NC O V T := «lemma:NChelper» O K T O V (by bk) h94 (by bk) (by bk)
  obtain ⟨k, l, h101⟩ := «proposition:45B» T O V x u y v i T O K (by bk) h79 (by bk) (by bk) (by bk) (by bk)
  have h106 : RT V O T T O K := «proposition:13» K O V T (by bk) (by bk)
  have h107 : RT T O K V O T := «lemma:RTsymmetric» V O T T O K h106
  have h109 : RT K O T V O T := «lemma:RTcongruence» T O K V O T K O T h107 (by bk)
  have h110 : RT V O T K O T := «lemma:RTsymmetric» K O T V O T h109
  have h114 : EA V O T T O k := «lemma:equalanglestransitive» V O T T O V T O k (by bk) (by bk)
  have h115 : RT T O k K O T := «lemma:RTcongruence» V O T K O T T O k h110 h114
  have h116 : RT K O T T O k := «lemma:RTsymmetric» T O k K O T h115
  have h121 : RA O T T := «lemma:ray4» O T T (Or.inr (Or.inl (show T = T by bk))) (by bk)
  have h122 : (SU K O T T k) ∧ (BE K O k) := «proposition:14» K O T T k h116 h121 (by bk)
  have h124 : (PG N K k l) ∧ (BE N T l) := «lemma:PGstack» N K O T k l (by bk) (by bk) (by bk)
  have h127 : BE I O k := «lemma:3.6a» K I O k (by bk) (by bk)
  have h128 : (PG J I k l) ∧ (BE J T l) := «lemma:PGstack» J I O T k l (by bk) (by bk) h127
  have h131 : PG I k l J := «lemma:PGrotate» J I k l (by bk)
  have h132 : PG I O T J := «lemma:PGrotate» J I O T (by bk)
  have h133 : PG O k l T := «lemma:PGrotate» T O k l (by bk)
  have h134 : EF t x y w J I O T := «axiom:EFsymmetric» J I O T t x y w (by bk)
  have h135 : EF t x y w I O T J := («axiom:EFpermutation» t x y w J I O T h134).1
  have h136 : EF I O T J t x y w := «axiom:EFsymmetric» t x y w I O T J h135
  have h137 : EF x u v y T O k l := «axiom:EFsymmetric» T O k l x u v y (by bk)
  have h138 : EF x u v y O k l T := («axiom:EFpermutation» x u v y T O k l h137).1
  have h139 : EF O k l T x u v y := «axiom:EFsymmetric» x u v y O k l T h138
  have h140 : EF I k l J t u v w := «lemma:PGadd» I k l J O T t u v w x y h131 h127 (by bk) h132 h133 (by bk) (by bk) (by bk) (by bk) (by bk) h136 h139
  have h141 : EF I k l J P Q R S := «axiom:EFtransitive» I k l J t u v w P Q R S h140 (by bk)
  have h142 : EF P Q R S I L M J := «axiom:EFsymmetric» I L M J P Q R S (by bk)
  have h143 : EF I k l J I L M J := «axiom:EFtransitive» I k l J P Q R S I L M J h141 h142
  have h144 : PG K k l N := «lemma:PGrotate» N K k l (by bk)
  have h145 : BE K I k := «lemma:3.6b» K I O k (by bk) (by bk)
  have h146 : BE N J l := «lemma:3.6b» N J T l (by bk) (by bk)
  obtain ⟨j, h147⟩ := «lemma:diagonalsbisect» K I J N (by bk)
  have h150 : (BE K j J) ∧ (EE K j j J) := (show MI K j J by bk)
  have h152 : (BE I j N) ∧ (EE I j j N) := (show MI I j N by bk)
  have h154 : PR K I J N := (show PG K I J N by bk).1
  have h155 : NC K I J := («lemma:parallelNC» K I J N h154).1
  have h156 : EF K I J N K I J N := «lemma:EFreflexive» K j J I N (by bk) (by bk) h155
  have h157 : EF K k l N K L M N := «lemma:PGadd» K k l N I J K L M N I J h144 h145 h146 (by bk) h131 (by bk) (by bk) (by bk) (by bk) (by bk) h156 h143
  have h158 : EF K k l N e f g h := «axiom:EFtransitive» K k l N K L M N e f g h h157 (by bk)
  have h159 : EF I O T J a b c d := «axiom:EFtransitive» I O T J t x y w a b c d h136 (by bk)
  obtain ⟨n, h160⟩ := «lemma:diagonalsbisect» K O T N h75
  have h163 : (BE K n T) ∧ (EE K n n T) := (show MI K n T by bk)
  have h165 : (BE O n N) ∧ (EE O n n N) := (show MI O n N by bk)
  have h167 : PR K O T N := h75.1
  have h168 : NC K O T := («lemma:parallelNC» K O T N h167).1
  have h169 : EF K O T N K O T N := «lemma:EFreflexive» K n T O N (by bk) (by bk) h168
  have h170 : TW A B C D a b c d K O T N := ⟨K, O, T, N, I, J, h75, (show BE K I O by bk), (show BE N J T by bk), (show PG K I J N by bk), h132, (show EF K I J N A B C D by bk), h159, h169⟩
  have h171 : EF O k l T E F G H := «axiom:EFtransitive» O k l T x u v y E F G H h139 (by bk)
  have h172 : TW K O T N E F G H e f g h := ⟨K, k, l, N, O, T, h144, (show BE K O k by bk), (show BE N T l by bk), h75, h133, h169, h171, h158⟩
  exact ⟨K, O, T, N, (show (TW A B C D a b c d K O T N) ∧ (TW K O T N E F G H e f g h) by bk)⟩

end Euclid
