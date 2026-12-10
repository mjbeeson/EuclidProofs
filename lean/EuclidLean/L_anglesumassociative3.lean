import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_anglesumNC
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumassociative3» (D E F G H J p q t A B C a b d : 𝕄) (h1 : AS D E F G H J p q t) (h2 : AS A B C p q t a b d) :
    ∃ U V W, AS A B C D E F U V W := by
  obtain ⟨r, h3⟩ := id h1
  have h4 : EA D E F p q r := h3.1
  have h5 : EA G H J r q t := h3.2.1
  have h6 : BE p r t := h3.2.2
  obtain ⟨c, h7⟩ := id h2
  have h8 : EA A B C a b c := h7.1
  have h9 : EA p q t c b d := h7.2.1
  have h10 : BE a c d := h7.2.2
  have h11 : EA a b c A B C := «lemma:equalanglessymmetric» A B C a b c h8
  have h12 : NC a b c := «lemma:equalanglesNC» A B C a b c h8
  have h13 : NE b c := («lemma:NCdistinct» a b c h12).2.1
  have h14 : EA p q r D E F := «lemma:equalanglessymmetric» D E F p q r h4
  have h15 : NC p q r := «lemma:equalanglesNC» D E F p q r h4
  have h16 : NE q p := («lemma:NCdistinct» p q r h15).2.2.2.1
  obtain ⟨P, h17⟩ := «lemma:layoff» b c q p h13 h16
  have h18 : RA b c P := h17.1
  have h19 : EE b P q p := h17.2
  have h20 : EA r q t G H J := «lemma:equalanglessymmetric» G H J r q t h5
  have h21 : NC r q t := «lemma:equalanglesNC» G H J r q t h5
  have h22 : NE q t := («lemma:NCdistinct» r q t h21).2.1
  have h23 : EA c b d p q t := «lemma:equalanglessymmetric» p q t c b d h9
  have h24 : NC c b d := «lemma:equalanglesNC» p q t c b d h9
  have h25 : NE b d := («lemma:NCdistinct» c b d h24).2.1
  obtain ⟨T, h26⟩ := «lemma:layoff» b d q t h25 h22
  have h27 : RA b d T := h26.1
  have h28 : EE b T q t := h26.2
  have h29 : EA c b d p q t := «lemma:equalanglessymmetric» p q t c b d h9
  have h30 : NC c b d := «lemma:equalanglesNC» p q t c b d h9
  have h31 : NC b c d := («lemma:NCorder» c b d h30).1
  have h32 : CO b c P := «lemma:rayimpliescollinear» b c P h18
  have h33 : b = b := «cn:equalityreflexive» b
  have h34 : CO b c b := Or.inr (Or.inl h33)
  have h35 : NE b P := «lemma:raystrict» b c P h18
  have h36 : NC b P d := «lemma:NChelper» b c d b P h31 h34 h32 h35
  have h37 : NC b d P := («lemma:NCorder» b P d h36).2.2.2.1
  have h38 : CO b d T := «lemma:rayimpliescollinear» b d T h27
  have h39 : CO b d b := Or.inr (Or.inl h33)
  have h40 : NE b T := «lemma:raystrict» b d T h27
  have h41 : NC b T P := «lemma:NChelper» b d P b T h37 h39 h38 h40
  have h43 : NE P T := («lemma:NCdistinct» b T P h41).2.2.2.2.1
  have h44 : NE p r := («lemma:betweennotequal» p r t h6).2.1
  obtain ⟨R, h45⟩ := «lemma:layoff» P T p r h43 h44
  have h46 : RA P T R := h45.1
  have h47 : EE P R p r := h45.2
  have h48 : EE b P q p := h17.2
  have h49 : EE b T q t := h26.2
  have h50 : EA p q t c b d := h7.2.1
  have h51 : EA c b d p q t := «lemma:equalanglessymmetric» p q t c b d h50
  have h52 : RA b P c := «lemma:ray5» b c P h18
  have h53 : RA b T d := «lemma:ray5» b d T h27
  have h54 : NC c b d := h24
  have h55 : EA c b d c b d := «lemma:equalanglesreflexive» c b d h54
  have h56 : EA c b d P b T := «lemma:equalangleshelper» c b d c b d P T h55 h18 h27
  have h57 : EA P b T c b d := «lemma:equalanglessymmetric» c b d P b T h56
  have h58 : EA P b T p q t := «lemma:equalanglestransitive» P b T c b d p q t h57 h51
  have h59 : EA p q t P b T := «lemma:equalanglessymmetric» P b T p q t h58
  have h60 : NC P b T := «lemma:equalanglesNC» p q t P b T h59
  have h61 : TR P b T := h60
  have h62 : EE P T p t := («proposition:04» b P q p T t h48 h49 h58).1
  have h63 : BE p r t := h3.2.2
  have h64 : EE p r P R := «lemma:congruencesymmetric» P R p r h47
  have h65 : BE p r t := h3.2.2
  have h66 : LT P R p t := ⟨r, h65, h64⟩
  have h67 : EE p t P T := «lemma:congruencesymmetric» P T p t h62
  have h68 : LT P R P T := «lemma:lessthancongruence» P R p t P T h66 h67
  have h69 : RA P R T := «lemma:ray5» P T R h46
  have h70 : BE P R T := «lemma:lessthanbetween» P R T h68 h69
  have h71 : NC P b T := («lemma:NCorder» b T P h41).2.2.1
  have h72 : TR P b T := h71
  have h73 : RA b P c := «lemma:ray5» b c P h18
  have h74 : RA b T d := «lemma:ray5» b d T h27
  obtain ⟨e, h75⟩ := «lemma:crossbar» P b T R c d h72 h70 h73 h74
  have h76 : RA b R e := h75.1
  have h77 : BE c e d := h75.2
  have h78 : BE a c d := h7.2.2
  have h79 : BE a c e := «axiom:innertransitivity» a c d e h78 h77
  have h80 : EA A B C a b c := h7.1
  have h81 : EA D E F p q r := h3.1
  have h82 : c = c := «cn:equalityreflexive» c
  have h83 : RA b c c := «lemma:ray4» b c c (Or.inr (Or.inl h82)) h13
  have h84 : NC p q r := «lemma:equalanglesNC» D E F p q r h81
  have h85 : EA p q r p q r := «lemma:equalanglesreflexive» p q r h84
  have h86 : p = p := «cn:equalityreflexive» p
  have h87 : r = r := «cn:equalityreflexive» r
  have h88 : RA q p p := «lemma:ray4» q p p (Or.inr (Or.inl h86)) h16
  have h89 : NE q r := («lemma:NCdistinct» p q r h84).2.1
  have h90 : RA q r r := «lemma:ray4» q r r (Or.inr (Or.inl h87)) h89
  have h91 : P = P := «cn:equalityreflexive» P
  have h92 : RA b P P := «lemma:ray4» b P P (Or.inr (Or.inl h91)) h35
  have h93 : R = R := «cn:equalityreflexive» R
  have h94 : NC P T b := («lemma:NCorder» P b T h71).2.2.2.1
  have h95 : NE P R := («lemma:betweennotequal» P R T h70).2.1
  have h96 : CO P T R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h70)))))
  have h97 : CO P T P := Or.inr (Or.inl h91)
  have h98 : NC P R b := «lemma:NChelper» P T b P R h94 h97 h96 h95
  have h99 : NE b R := («lemma:NCdistinct» P R b h98).2.2.2.2.1
  have h100 : RA b R R := «lemma:ray4» b R R (Or.inr (Or.inl h93)) h99
  have h101 : EE q p b P := «lemma:congruencesymmetric» b P q p h48
  have h102 : EE p r P R := «lemma:congruencesymmetric» P R p r h47
  have h103 : EE p t P T := h67
  have h104 : EE p q P b := («lemma:congruenceflip» q p b P h101).1
  have h105 : T = T := «cn:equalityreflexive» T
  have h106 : t = t := «cn:equalityreflexive» t
  have h107 : q = q := «cn:equalityreflexive» q
  have h108 : RA P T T := «lemma:ray4» P T T (Or.inr (Or.inl h105)) h43
  have h109 : NE P b := «lemma:inequalitysymmetric» b P h35
  have h110 : b = b := «cn:equalityreflexive» b
  have h111 : RA P b b := «lemma:ray4» P b b (Or.inr (Or.inl h110)) h109
  have h112 : NE p t := («lemma:betweennotequal» p r t h65).2.2
  have h113 : RA p t t := «lemma:ray4» p t t (Or.inr (Or.inl h106)) h112
  have h114 : NE p q := «lemma:inequalitysymmetric» q p h16
  have h115 : RA p q q := «lemma:ray4» p q q (Or.inr (Or.inl h107)) h114
  have h116 : NC p q t := «lemma:anglesumNC» D E F G H J p q t h1
  have h117 : NC q p t := («lemma:NCorder» p q t h116).1
  have h118 : EE q t b T := «lemma:congruencesymmetric» b T q t h49
  have h119 : EA q p t b P T := ⟨q, t, b, T, h115, h113, h111, h108, h104, h103, h118, h117⟩
  have h120 : NC b P T := «lemma:equalanglesNC» q p t b P T h119
  have h121 : NC P T b := («lemma:NCorder» b P T h120).2.1
  have h122 : EA q p t q p t := «lemma:equalanglesreflexive» q p t h117
  have h123 : NC b P T := («lemma:NCorder» P b T h71).1
  have h124 : EA b P T b P T := «lemma:equalanglesreflexive» b P T h123
  have h125 : RA p t r := «lemma:ray4» p r t (Or.inl h65) h112
  have h126 : EA q p t q p r := «lemma:equalangleshelper» q p t q p t q r h122 h115 h125
  have h127 : EA q p r q p t := «lemma:equalanglessymmetric» q p t q p r h126
  have h128 : EA q p r b P T := «lemma:equalanglestransitive» q p r q p t b P T h127 h119
  have h129 : RA P b b := «lemma:ray4» P b b (Or.inr (Or.inl h110)) h109
  have h130 : RA P T R := «lemma:ray4» P R T (Or.inl h70) h43
  have h131 : EA b P T b P T := «lemma:equalanglesreflexive» b P T h123
  have h132 : EA b P T b P R := «lemma:equalangleshelper» b P T b P T b R h131 h129 h130
  have h133 : EA q p r b P R := «lemma:equalanglestransitive» q p r b P T b P R h128 h132
  have h134 : EE q r b R := («proposition:04» p q P b r R h104 h102 h133).1
  have h135 : EA p q r P b R := ⟨p, r, P, R, h88, h90, h92, h100, h101, h134, h102, h84⟩
  have h136 : EA p q r c b e := «lemma:equalangleshelper» p q r P b R c e h135 h73 h76
  have h137 : EA D E F c b e := «lemma:equalanglestransitive» D E F p q r c b e h81 h136
  have h138 : AS A B C D E F a b e := ⟨c, h80, h137, h79⟩
  exact ⟨a, b, e, h138⟩

end Euclid
