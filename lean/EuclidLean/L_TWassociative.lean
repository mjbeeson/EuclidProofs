import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGadd
import EuclidLean.L_PGrotate
import EuclidLean.L_PGstack
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_ray4
import EuclidLean.Prop13
import EuclidLean.Prop14
import EuclidLean.Prop45B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWassociative» (A B C D a b c d P Q R S E F G H e f g h : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW P Q R S E F G H e f g h) :
    ∃ X Y Z U, (TW a b c d E F G H X Y Z U) ∧ (TW A B C D X Y Z U e f g h) := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  have h4 : PG K L M N := h3.1
  have h5 : BE K I L := h3.2.1
  have h6 : BE N J M := h3.2.2.1
  have h7 : PG K I J N := h3.2.2.2.1
  have h8 : PG I L M J := h3.2.2.2.2.1
  have h9 : EF K I J N A B C D := h3.2.2.2.2.2.1
  have h10 : EF I L M J a b c d := h3.2.2.2.2.2.2.1
  have h11 : EF K L M N P Q R S := h3.2.2.2.2.2.2.2
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h13 : PG t u v w := h12.1
  have h14 : BE t x u := h12.2.1
  have h15 : BE w y v := h12.2.2.1
  have h16 : PG t x y w := h12.2.2.2.1
  have h17 : PG x u v y := h12.2.2.2.2.1
  have h18 : EF t x y w P Q R S := h12.2.2.2.2.2.1
  have h19 : EF x u v y E F G H := h12.2.2.2.2.2.2.1
  have h20 : EF t u v w e f g h := h12.2.2.2.2.2.2.2
  have h21 : PR x u v y := h17.1
  have h22 : (NC x u v) ∧ (NC x v y) ∧ (NC u v y) ∧ (NC x u y) := «lemma:parallelNC» x u v y h21
  have h23 : NC x u y := h22.2.2.2
  have h24 : NC u v y := h22.2.2.1
  have h25 : NC v u y := («lemma:NCorder» u v y h24).1
  obtain ⟨o, h26⟩ := «lemma:diagonalsbisect» x u v y h17
  have h27 : MI x o v := h26.1
  have h28 : MI u o y := h26.2
  have h29 : (BE x o v) ∧ (EE x o o v) := h27
  have h30 : BE x o v := h29.1
  have h31 : (BE u o y) ∧ (EE u o o y) := h28
  have h32 : BE u o y := h31.1
  have h33 : PR K L M N := h4.1
  have h34 : NC K L M := («lemma:parallelNC» K L M N h33).1
  have h35 : NC M L K := («lemma:NCorder» K L M h34).2.2.2.2
  have h36 : NE K L := («lemma:NCdistinct» K L M h34).1
  obtain ⟨W, h37⟩ := «lemma:extension» K L K L h36 h36
  have h38 : BE K L W := h37.1
  have h39 : NC L K M := («lemma:NCorder» K L M h34).1
  have h40 : L = L := «cn:equalityreflexive» L
  have h41 : CO L K L := Or.inr (Or.inl h40)
  have h42 : CO K L W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
  have h43 : CO L K W := («lemma:collinearorder» K L W h42).1
  have h44 : NE L W := («lemma:betweennotequal» K L W h38).1
  have h45 : NC L W M := «lemma:NChelper» L K M L W h39 h41 h43 h44
  have h46 : NC M L W := («lemma:NCorder» L W M h45).2.2.1
  obtain ⟨O, T, h47⟩ := «proposition:45B» M L W x u y v o M L K h46 h23 h25 h30 h32 h35
  have h48 : PG M L O T := h47.1
  have h49 : EA M L O M L W := h47.2.1
  have h50 : EF M L O T x u v y := h47.2.2.1
  have h51 : OS O M L K := h47.2.2.2
  have h52 : RT W L M M L K := «proposition:13» K L W M h38 h46
  have h53 : RT M L K W L M := «lemma:RTsymmetric» W L M M L K h52
  have h54 : EA M L K K L M := «lemma:ABCequalsCBA» M L K h35
  have h55 : RT K L M W L M := «lemma:RTcongruence» M L K W L M K L M h53 h54
  have h56 : RT W L M K L M := «lemma:RTsymmetric» K L M W L M h55
  have h57 : EA M L W M L O := «lemma:equalanglessymmetric» M L O M L W h49
  have h58 : NC W L M := («lemma:NCorder» L W M h45).1
  have h59 : EA W L M M L W := «lemma:ABCequalsCBA» W L M h58
  have h60 : EA W L M M L O := «lemma:equalanglestransitive» W L M M L W M L O h59 h57
  have h61 : RT M L O K L M := «lemma:RTcongruence» W L M K L M M L O h56 h60
  have h62 : RT K L M M L O := «lemma:RTsymmetric» M L O K L M h61
  have h63 : NE M L := («lemma:NCdistinct» M L W h46).1
  have h64 : NE L M := «lemma:inequalitysymmetric» M L h63
  have h65 : M = M := «cn:equalityreflexive» M
  have h66 : (BE L M M) ∨ (M = M) ∨ (BE L M M) := Or.inr (Or.inl h65)
  have h67 : RA L M M := «lemma:ray4» L M M (Or.inr (Or.inl h65)) h64
  have h68 : (SU K L M M O) ∧ (BE K L O) := «proposition:14» K L M M O h62 h67 h51
  have h69 : BE K L O := h68.2
  have h70 : PG L M N K := «lemma:PGrotate» K L M N h4
  have h71 : PG M N K L := «lemma:PGrotate» L M N K h70
  have h72 : PG N K L M := «lemma:PGrotate» M N K L h71
  have h73 : (PG N K O T) ∧ (BE N M T) := «lemma:PGstack» N K L M O T h72 h48 h69
  have h74 : PG N K O T := h73.1
  have h75 : BE N M T := h73.2
  have h76 : PG L M J I := «lemma:PGrotate» I L M J h8
  have h77 : PG M J I L := «lemma:PGrotate» L M J I h76
  have h78 : PG J I L M := «lemma:PGrotate» M J I L h77
  have h79 : BE I L O := «lemma:3.6a» K I L O h5 h69
  have h80 : (PG J I O T) ∧ (BE J M T) := «lemma:PGstack» J I L M O T h78 h48 h79
  have h81 : PG J I O T := h80.1
  have h82 : BE J M T := h80.2
  have h83 : PG L O T M := «lemma:PGrotate» M L O T h48
  have h84 : PG I O T J := «lemma:PGrotate» J I O T h81
  have h85 : EF x u v y M L O T := «axiom:EFsymmetric» M L O T x u v y h50
  have h86 : EF x u v y L O T M := («axiom:EFpermutation» x u v y M L O T h85).1
  have h87 : EF L O T M x u v y := «axiom:EFsymmetric» x u v y L O T M h86
  have h88 : EF L O T M E F G H := «axiom:EFtransitive» L O T M x u v y E F G H h87 h19
  have h89 : PR I O T J := h84.1
  have h90 : NC I O T := («lemma:parallelNC» I O T J h89).1
  obtain ⟨q, h91⟩ := «lemma:diagonalsbisect» I O T J h84
  have h92 : MI I q T := h91.1
  have h93 : MI O q J := h91.2
  have h94 : (BE I q T) ∧ (EE I q q T) := h92
  have h95 : BE I q T := h94.1
  have h96 : (BE O q J) ∧ (EE O q q J) := h93
  have h97 : BE O q J := h96.1
  have h98 : EF I O T J I O T J := «lemma:EFreflexive» I q T O J h95 h97 h90
  have h99 : TW a b c d E F G H I O T J := ⟨I, O, T, J, L, M, h84, h79, h82, h8, h83, h10, h88, h98⟩
  have h100 : PG K O T N := «lemma:PGrotate» N K O T h74
  have h101 : BE K I O := «lemma:3.6b» K I L O h5 h69
  have h102 : BE N J T := «lemma:3.6b» N J M T h6 h75
  have h103 : EF P Q R S t x y w := «axiom:EFsymmetric» t x y w P Q R S h18
  have h104 : EF K L M N t x y w := «axiom:EFtransitive» K L M N P Q R S t x y w h11 h103
  have h105 : EF K O T N t u v w := «lemma:PGadd» K O T N L M t u v w x y h100 h69 h75 h4 h83 h13 h14 h15 h16 h17 h104 h87
  have h106 : EF K O T N e f g h := «axiom:EFtransitive» K O T N t u v w e f g h h105 h20
  have h107 : TW A B C D I O T J e f g h := ⟨K, O, T, N, I, J, h100, h101, h102, h7, h84, h9, h98, h106⟩
  have h108 : (TW a b c d E F G H I O T J) ∧ (TW A B C D I O T J e f g h) := ⟨h99, h107⟩
  exact ⟨I, O, T, J, h108⟩

end Euclid
