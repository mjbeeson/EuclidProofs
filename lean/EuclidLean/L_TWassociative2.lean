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

theorem «lemma:TWassociative2» (A B C D P Q R S e f g h a b c d E F G H : 𝕄) (h1 : TW A B C D P Q R S e f g h) (h2 : TW a b c d E F G H P Q R S) :
    ∃ X Y Z U, (TW A B C D a b c d X Y Z U) ∧ (TW X Y Z U E F G H e f g h) := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  have h4 : PG K L M N := h3.1
  have h5 : BE K I L := h3.2.1
  have h6 : BE N J M := h3.2.2.1
  have h7 : PG K I J N := h3.2.2.2.1
  have h8 : PG I L M J := h3.2.2.2.2.1
  have h9 : EF K I J N A B C D := h3.2.2.2.2.2.1
  have h10 : EF I L M J P Q R S := h3.2.2.2.2.2.2.1
  have h11 : EF K L M N e f g h := h3.2.2.2.2.2.2.2
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h13 : PG t u v w := h12.1
  have h14 : BE t x u := h12.2.1
  have h15 : BE w y v := h12.2.2.1
  have h16 : PG t x y w := h12.2.2.2.1
  have h17 : PG x u v y := h12.2.2.2.2.1
  have h18 : EF t x y w a b c d := h12.2.2.2.2.2.1
  have h19 : EF x u v y E F G H := h12.2.2.2.2.2.2.1
  have h20 : EF t u v w P Q R S := h12.2.2.2.2.2.2.2
  have h21 : PR K I J N := h7.1
  have h22 : NC K I J := («lemma:parallelNC» K I J N h21).1
  have h23 : PR t x y w := h16.1
  have h24 : NC t x w := («lemma:parallelNC» t x y w h23).2.2.2
  have h25 : NC x y w := («lemma:parallelNC» t x y w h23).2.2.1
  have h26 : NC y x w := («lemma:NCorder» x y w h25).1
  obtain ⟨o, h27⟩ := «lemma:diagonalsbisect» t x y w h16
  have h28 : MI t o y := h27.1
  have h29 : MI x o w := h27.2
  have h30 : (BE t o y) ∧ (EE t o o y) := h28
  have h31 : BE t o y := h30.1
  have h32 : (BE x o w) ∧ (EE x o o w) := h29
  have h33 : BE x o w := h32.1
  have h34 : NE K I := («lemma:NCdistinct» K I J h22).1
  obtain ⟨W, h35⟩ := «lemma:extension» K I K I h34 h34
  have h36 : BE K I W := h35.1
  have h37 : NC I K J := («lemma:NCorder» K I J h22).1
  have h38 : I = I := «cn:equalityreflexive» I
  have h39 : CO I K I := Or.inr (Or.inl h38)
  have h40 : CO K I W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36))))
  have h41 : CO I K W := («lemma:collinearorder» K I W h40).1
  have h42 : NE I W := («lemma:betweennotequal» K I W h36).1
  have h43 : NC I W J := «lemma:NChelper» I K J I W h37 h39 h41 h42
  have h44 : NC J I W := («lemma:NCorder» I W J h43).2.2.1
  have h45 : NC J I K := («lemma:NCorder» I K J h37).2.2.1
  obtain ⟨O, T, h46⟩ := «proposition:45B» J I W t x w y o J I K h44 h24 h26 h31 h33 h45
  have h47 : PG J I O T := h46.1
  have h48 : EA J I O J I W := h46.2.1
  have h49 : EF J I O T t x y w := h46.2.2.1
  have h50 : OS O J I K := h46.2.2.2
  have h51 : RT W I J J I K := «proposition:13» K I W J h36 h44
  have h52 : RT J I K W I J := «lemma:RTsymmetric» W I J J I K h51
  have h53 : EA J I K K I J := «lemma:ABCequalsCBA» J I K h45
  have h54 : RT K I J W I J := «lemma:RTcongruence» J I K W I J K I J h52 h53
  have h55 : RT W I J K I J := «lemma:RTsymmetric» K I J W I J h54
  have h56 : EA J I W J I O := «lemma:equalanglessymmetric» J I O J I W h48
  have h57 : NC W I J := («lemma:NCorder» I W J h43).1
  have h58 : EA W I J J I W := «lemma:ABCequalsCBA» W I J h57
  have h59 : EA W I J J I O := «lemma:equalanglestransitive» W I J J I W J I O h58 h56
  have h60 : RT J I O K I J := «lemma:RTcongruence» W I J K I J J I O h55 h59
  have h61 : RT K I J J I O := «lemma:RTsymmetric» J I O K I J h60
  have h62 : NE J I := («lemma:NCdistinct» J I K h45).1
  have h63 : NE I J := «lemma:inequalitysymmetric» J I h62
  have h64 : J = J := «cn:equalityreflexive» J
  have h65 : (BE I J J) ∨ (J = J) ∨ (BE I J J) := Or.inr (Or.inl h64)
  have h66 : RA I J J := «lemma:ray4» I J J (Or.inr (Or.inl h64)) h63
  have h67 : (SU K I J J O) ∧ (BE K I O) := «proposition:14» K I J J O h61 h66 h50
  have h68 : BE K I O := h67.2
  have h69 : PG I J N K := «lemma:PGrotate» K I J N h7
  have h70 : PG J N K I := «lemma:PGrotate» I J N K h69
  have h71 : PG N K I J := «lemma:PGrotate» J N K I h70
  have h72 : (PG N K O T) ∧ (BE N J T) := «lemma:PGstack» N K I J O T h71 h47 h68
  have h73 : PG N K O T := h72.1
  have h74 : BE N J T := h72.2
  have h75 : PG K O T N := «lemma:PGrotate» N K O T h73
  have h76 : PR K O T N := h75.1
  have h77 : NC K O T := («lemma:parallelNC» K O T N h76).1
  have h78 : PR x u v y := h17.1
  have h79 : NC x u y := («lemma:parallelNC» x u v y h78).2.2.2
  have h80 : NC u v y := («lemma:parallelNC» x u v y h78).2.2.1
  have h81 : NC v u y := («lemma:NCorder» u v y h80).1
  obtain ⟨i, h82⟩ := «lemma:diagonalsbisect» x u v y h17
  have h83 : MI x i v := h82.1
  have h84 : MI u i y := h82.2
  have h85 : (BE x i v) ∧ (EE x i i v) := h83
  have h86 : BE x i v := h85.1
  have h87 : (BE u i y) ∧ (EE u i i y) := h84
  have h88 : BE u i y := h87.1
  have h89 : NE K O := («lemma:NCdistinct» K O T h77).1
  obtain ⟨V, h90⟩ := «lemma:extension» K O K O h89 h89
  have h91 : BE K O V := h90.1
  have h92 : NC O K T := («lemma:NCorder» K O T h77).1
  have h93 : O = O := «cn:equalityreflexive» O
  have h94 : CO O K O := Or.inr (Or.inl h93)
  have h95 : CO K O V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h91))))
  have h96 : CO O K V := («lemma:collinearorder» K O V h95).1
  have h97 : NE O V := («lemma:betweennotequal» K O V h91).1
  have h98 : NC O V T := «lemma:NChelper» O K T O V h92 h94 h96 h97
  have h99 : NC T O V := («lemma:NCorder» O V T h98).2.2.1
  have h100 : NC T O K := («lemma:NCorder» O K T h92).2.2.1
  obtain ⟨k, l, h101⟩ := «proposition:45B» T O V x u y v i T O K h99 h79 h81 h86 h88 h100
  have h102 : PG T O k l := h101.1
  have h103 : EA T O k T O V := h101.2.1
  have h104 : EF T O k l x u v y := h101.2.2.1
  have h105 : OS k T O K := h101.2.2.2
  have h106 : RT V O T T O K := «proposition:13» K O V T h91 h99
  have h107 : RT T O K V O T := «lemma:RTsymmetric» V O T T O K h106
  have h108 : EA T O K K O T := «lemma:ABCequalsCBA» T O K h100
  have h109 : RT K O T V O T := «lemma:RTcongruence» T O K V O T K O T h107 h108
  have h110 : RT V O T K O T := «lemma:RTsymmetric» K O T V O T h109
  have h111 : EA T O V T O k := «lemma:equalanglessymmetric» T O k T O V h103
  have h112 : NC V O T := («lemma:NCorder» O V T h98).1
  have h113 : EA V O T T O V := «lemma:ABCequalsCBA» V O T h112
  have h114 : EA V O T T O k := «lemma:equalanglestransitive» V O T T O V T O k h113 h111
  have h115 : RT T O k K O T := «lemma:RTcongruence» V O T K O T T O k h110 h114
  have h116 : RT K O T T O k := «lemma:RTsymmetric» T O k K O T h115
  have h117 : NE T O := («lemma:NCdistinct» T O K h100).1
  have h118 : NE O T := «lemma:inequalitysymmetric» T O h117
  have h119 : T = T := «cn:equalityreflexive» T
  have h120 : (BE O T T) ∨ (T = T) ∨ (BE O T T) := Or.inr (Or.inl h119)
  have h121 : RA O T T := «lemma:ray4» O T T (Or.inr (Or.inl h119)) h118
  have h122 : (SU K O T T k) ∧ (BE K O k) := «proposition:14» K O T T k h116 h121 h105
  have h123 : BE K O k := h122.2
  have h124 : (PG N K k l) ∧ (BE N T l) := «lemma:PGstack» N K O T k l h73 h102 h123
  have h125 : PG N K k l := h124.1
  have h126 : BE N T l := h124.2
  have h127 : BE I O k := «lemma:3.6a» K I O k h68 h123
  have h128 : (PG J I k l) ∧ (BE J T l) := «lemma:PGstack» J I O T k l h47 h102 h127
  have h129 : PG J I k l := h128.1
  have h130 : BE J T l := h128.2
  have h131 : PG I k l J := «lemma:PGrotate» J I k l h129
  have h132 : PG I O T J := «lemma:PGrotate» J I O T h47
  have h133 : PG O k l T := «lemma:PGrotate» T O k l h102
  have h134 : EF t x y w J I O T := «axiom:EFsymmetric» J I O T t x y w h49
  have h135 : EF t x y w I O T J := («axiom:EFpermutation» t x y w J I O T h134).1
  have h136 : EF I O T J t x y w := «axiom:EFsymmetric» t x y w I O T J h135
  have h137 : EF x u v y T O k l := «axiom:EFsymmetric» T O k l x u v y h104
  have h138 : EF x u v y O k l T := («axiom:EFpermutation» x u v y T O k l h137).1
  have h139 : EF O k l T x u v y := «axiom:EFsymmetric» x u v y O k l T h138
  have h140 : EF I k l J t u v w := «lemma:PGadd» I k l J O T t u v w x y h131 h127 h130 h132 h133 h13 h14 h15 h16 h17 h136 h139
  have h141 : EF I k l J P Q R S := «axiom:EFtransitive» I k l J t u v w P Q R S h140 h20
  have h142 : EF P Q R S I L M J := «axiom:EFsymmetric» I L M J P Q R S h10
  have h143 : EF I k l J I L M J := «axiom:EFtransitive» I k l J P Q R S I L M J h141 h142
  have h144 : PG K k l N := «lemma:PGrotate» N K k l h125
  have h145 : BE K I k := «lemma:3.6b» K I O k h68 h123
  have h146 : BE N J l := «lemma:3.6b» N J T l h74 h126
  obtain ⟨j, h147⟩ := «lemma:diagonalsbisect» K I J N h7
  have h148 : MI K j J := h147.1
  have h149 : MI I j N := h147.2
  have h150 : (BE K j J) ∧ (EE K j j J) := h148
  have h151 : BE K j J := h150.1
  have h152 : (BE I j N) ∧ (EE I j j N) := h149
  have h153 : BE I j N := h152.1
  have h154 : PR K I J N := h7.1
  have h155 : NC K I J := («lemma:parallelNC» K I J N h154).1
  have h156 : EF K I J N K I J N := «lemma:EFreflexive» K j J I N h151 h153 h155
  have h157 : EF K k l N K L M N := «lemma:PGadd» K k l N I J K L M N I J h144 h145 h146 h7 h131 h4 h5 h6 h7 h8 h156 h143
  have h158 : EF K k l N e f g h := «axiom:EFtransitive» K k l N K L M N e f g h h157 h11
  have h159 : EF I O T J a b c d := «axiom:EFtransitive» I O T J t x y w a b c d h136 h18
  obtain ⟨n, h160⟩ := «lemma:diagonalsbisect» K O T N h75
  have h161 : MI K n T := h160.1
  have h162 : MI O n N := h160.2
  have h163 : (BE K n T) ∧ (EE K n n T) := h161
  have h164 : BE K n T := h163.1
  have h165 : (BE O n N) ∧ (EE O n n N) := h162
  have h166 : BE O n N := h165.1
  have h167 : PR K O T N := h75.1
  have h168 : NC K O T := («lemma:parallelNC» K O T N h167).1
  have h169 : EF K O T N K O T N := «lemma:EFreflexive» K n T O N h164 h166 h168
  have h170 : TW A B C D a b c d K O T N := ⟨K, O, T, N, I, J, h75, h68, h74, h7, h132, h9, h159, h169⟩
  have h171 : EF O k l T E F G H := «axiom:EFtransitive» O k l T x u v y E F G H h139 h19
  have h172 : TW K O T N E F G H e f g h := ⟨K, k, l, N, O, T, h144, h123, h126, h75, h133, h169, h171, h158⟩
  have h173 : (TW A B C D a b c d K O T N) ∧ (TW K O T N E F G H e f g h) := ⟨h170, h172⟩
  exact ⟨K, O, T, N, h173⟩

end Euclid
