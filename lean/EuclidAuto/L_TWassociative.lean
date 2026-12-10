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

theorem «lemma:TWassociative» (A B C D a b c d P Q R S E F G H e f g h : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW P Q R S E F G H e f g h) :
    ∃ X Y Z U, (TW a b c d E F G H X Y Z U) ∧ (TW A B C D X Y Z U e f g h) := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h21 : PR x u v y := (show PG x u v y by bk).1
  have h22 : (NC x u v) ∧ (NC x v y) ∧ (NC u v y) ∧ (NC x u y) := «lemma:parallelNC» x u v y h21
  obtain ⟨o, h26⟩ := «lemma:diagonalsbisect» x u v y (by bk)
  have h29 : (BE x o v) ∧ (EE x o o v) := (show MI x o v by bk)
  have h31 : (BE u o y) ∧ (EE u o o y) := (show MI u o y by bk)
  have h33 : PR K L M N := (show PG K L M N by bk).1
  have h34 : NC K L M := («lemma:parallelNC» K L M N h33).1
  obtain ⟨W, h37⟩ := «lemma:extension» K L K L (by bk) (by bk)
  have h41 : CO L K L := Or.inr (Or.inl (show L = L by bk))
  have h42 : CO K L W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K L W by bk)))))
  have h45 : NC L W M := «lemma:NChelper» L K M L W (by bk) h41 (by bk) (by bk)
  obtain ⟨O, T, h47⟩ := «proposition:45B» M L W x u y v o M L K (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h52 : RT W L M M L K := «proposition:13» K L W M (by bk) (by bk)
  have h53 : RT M L K W L M := «lemma:RTsymmetric» W L M M L K h52
  have h55 : RT K L M W L M := «lemma:RTcongruence» M L K W L M K L M h53 (by bk)
  have h56 : RT W L M K L M := «lemma:RTsymmetric» K L M W L M h55
  have h60 : EA W L M M L O := «lemma:equalanglestransitive» W L M M L W M L O (by bk) (by bk)
  have h61 : RT M L O K L M := «lemma:RTcongruence» W L M K L M M L O h56 h60
  have h62 : RT K L M M L O := «lemma:RTsymmetric» M L O K L M h61
  have h67 : RA L M M := «lemma:ray4» L M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
  have h68 : (SU K L M M O) ∧ (BE K L O) := «proposition:14» K L M M O h62 h67 (by bk)
  have h70 : PG L M N K := «lemma:PGrotate» K L M N (by bk)
  have h71 : PG M N K L := «lemma:PGrotate» L M N K h70
  have h72 : PG N K L M := «lemma:PGrotate» M N K L h71
  have h73 : (PG N K O T) ∧ (BE N M T) := «lemma:PGstack» N K L M O T h72 (by bk) (by bk)
  have h76 : PG L M J I := «lemma:PGrotate» I L M J (by bk)
  have h77 : PG M J I L := «lemma:PGrotate» L M J I h76
  have h78 : PG J I L M := «lemma:PGrotate» M J I L h77
  have h79 : BE I L O := «lemma:3.6a» K I L O (by bk) (by bk)
  have h80 : (PG J I O T) ∧ (BE J M T) := «lemma:PGstack» J I L M O T h78 (by bk) h79
  have h83 : PG L O T M := «lemma:PGrotate» M L O T (by bk)
  have h84 : PG I O T J := «lemma:PGrotate» J I O T (by bk)
  have h85 : EF x u v y M L O T := «axiom:EFsymmetric» M L O T x u v y (by bk)
  have h86 : EF x u v y L O T M := («axiom:EFpermutation» x u v y M L O T h85).1
  have h87 : EF L O T M x u v y := «axiom:EFsymmetric» x u v y L O T M h86
  have h88 : EF L O T M E F G H := «axiom:EFtransitive» L O T M x u v y E F G H h87 (by bk)
  have h89 : PR I O T J := h84.1
  have h90 : NC I O T := («lemma:parallelNC» I O T J h89).1
  obtain ⟨q, h91⟩ := «lemma:diagonalsbisect» I O T J h84
  have h94 : (BE I q T) ∧ (EE I q q T) := (show MI I q T by bk)
  have h96 : (BE O q J) ∧ (EE O q q J) := (show MI O q J by bk)
  have h98 : EF I O T J I O T J := «lemma:EFreflexive» I q T O J (by bk) (by bk) h90
  have h99 : TW a b c d E F G H I O T J := ⟨I, O, T, J, L, M, h84, h79, (show BE J M T by bk), (show PG I L M J by bk), h83, (show EF I L M J a b c d by bk), h88, h98⟩
  have h100 : PG K O T N := «lemma:PGrotate» N K O T (by bk)
  have h101 : BE K I O := «lemma:3.6b» K I L O (by bk) (by bk)
  have h102 : BE N J T := «lemma:3.6b» N J M T (by bk) (by bk)
  have h103 : EF P Q R S t x y w := «axiom:EFsymmetric» t x y w P Q R S (by bk)
  have h104 : EF K L M N t x y w := «axiom:EFtransitive» K L M N P Q R S t x y w (by bk) h103
  have h105 : EF K O T N t u v w := «lemma:PGadd» K O T N L M t u v w x y h100 (by bk) (by bk) (by bk) h83 (by bk) (by bk) (by bk) (by bk) (by bk) h104 h87
  have h106 : EF K O T N e f g h := «axiom:EFtransitive» K O T N t u v w e f g h h105 (by bk)
  have h107 : TW A B C D I O T J e f g h := ⟨K, O, T, N, I, J, h100, h101, h102, (show PG K I J N by bk), h84, (show EF K I J N A B C D by bk), h98, h106⟩
  exact ⟨I, O, T, J, (show (TW a b c d E F G H I O T J) ∧ (TW A B C D I O T J e f g h) by bk)⟩

end Euclid
