import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_differenceofparts
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_layoff
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_raystrict
import EuclidLean.L_supplements
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleaddition2» (A B C D E F P Q R p q r : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA P Q R p q r) :
    AS A B C D E F p q r := by
  obtain ⟨X, h3⟩ := id h1
  have h4 : EA A B C P Q X := h3.1
  have h5 : EA D E F X Q R := h3.2.1
  have h6 : BE P X R := h3.2.2
  have h7 : EA p q r P Q R := «lemma:equalanglessymmetric» P Q R p q r h2
  have h8 : NC P Q R := «lemma:equalanglesNC» p q r P Q R h7
  have h9 : NE Q P := («lemma:NCdistinct» P Q R h8).2.2.2.1
  have h10 : NC p q r := «lemma:equalanglesNC» P Q R p q r h2
  have h11 : NE q p := («lemma:NCdistinct» p q r h10).2.2.2.1
  have h12 : NE q r := («lemma:NCdistinct» p q r h10).2.1
  have h13 : NE Q R := («lemma:NCdistinct» P Q R h8).2.1
  obtain ⟨m, h14⟩ := «lemma:layoff» q p Q P h11 h9
  have h15 : RA q p m := h14.1
  have h16 : EE q m Q P := h14.2
  have h17 : EE Q P q m := «lemma:congruencesymmetric» q m Q P h16
  have h18 : NE q m := «axiom:nocollapse» Q P q m h9 h17
  obtain ⟨n, h19⟩ := «lemma:layoff» q r Q R h12 h13
  have h20 : RA q r n := h19.1
  have h21 : EE q n Q R := h19.2
  have h22 : EE Q R q n := «lemma:congruencesymmetric» q n Q R h21
  have h23 : NE q n := «axiom:nocollapse» Q R q n h13 h22
  have h24 : m = m := «cn:equalityreflexive» m
  have h25 : n = n := «cn:equalityreflexive» n
  have h26 : RA q m m := «lemma:ray4» q m m (Or.inr (Or.inl h24)) h18
  have h27 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl h25)) h23
  have h28 : EE q n q n := «cn:congruencereflexive» q n
  have h29 : EE q m q m := «cn:congruencereflexive» q m
  have h30 : EE m n m n := «cn:congruencereflexive» m n
  have h31 : (RA q m m) ∧ (RA q n n) ∧ (RA q p m) ∧ (RA q r n) ∧ (EE q m q m) ∧ (EE q n q n) ∧ (EE m n m n) ∧ (NC p q r) := ⟨h26, h27, h15, h20, h29, h28, h30, h10⟩
  have h32 : EA p q r m q n := ⟨m, n, m, n, h15, h20, h26, h27, h29, h28, h30, h10⟩
  have h33 : NC m q n := «lemma:equalanglesNC» p q r m q n h32
  have h34 : NE m n := («lemma:NCdistinct» m q n h33).2.2.1
  have h35 : NE P X := («lemma:betweennotequal» P X R h6).2.1
  obtain ⟨x, h36⟩ := «lemma:layoff» m n P X h34 h35
  have h37 : RA m n x := h36.1
  have h38 : EE m x P X := h36.2
  have h39 : BE P X R := h3.2.2
  have h40 : EE P X m x := «lemma:congruencesymmetric» m x P X h38
  have h41 : P = P := «cn:equalityreflexive» P
  have h42 : R = R := «cn:equalityreflexive» R
  have h43 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl h41)) h9
  have h44 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl h42)) h13
  have h45 : NC P Q R := «lemma:equalanglesNC» p q r P Q R h7
  have h46 : EA P Q R m q n := «lemma:equalanglestransitive» P Q R p q r m q n h2 h32
  have h47 : (EE Q P q m) ∧ (EE Q R q n) ∧ (EA P Q R m q n) := ⟨h17, h22, h46⟩
  have h48 : (EE P R m n) ∧ (EA Q P R q m n) ∧ (EA Q R P q n m) := «proposition:04» Q P q m R n h17 h22 h46
  have h49 : EE P R m n := h48.1
  have h50 : EA Q P R q m n := h48.2.1
  have h51 : EA Q R P q n m := h48.2.2
  have h52 : NC q m n := «lemma:equalanglesNC» Q P R q m n h50
  have h53 : NE m q := («lemma:NCdistinct» m q n h33).1
  have h54 : EE P X P X := «cn:congruencereflexive» P X
  have h55 : LT P X P R := ⟨X, h39, h54⟩
  have h56 : (BE P X R) ∧ (EE P X m x) ∧ (EE P R m n) ∧ (RA m n x) := ⟨h6, h40, h49, h37⟩
  have h57 : LT P X m n := «lemma:lessthancongruence» P X P R m n h55 h49
  have h58 : LT m x m n := «lemma:lessthancongruence2» P X m n m x h57 h40
  have h59 : RA m x n := «lemma:ray5» m n x h37
  have h60 : BE m x n := «lemma:lessthanbetween» m x n h58 h59
  have h61 : EA R P Q n m q := «lemma:equalanglesflip» Q P R q m n h50
  have h62 : RA P X R := «lemma:ray4» P R X (Or.inr (Or.inr (h39))) h35
  have h63 : q = q := «cn:equalityreflexive» q
  have h64 : Q = Q := «cn:equalityreflexive» Q
  have h65 : RA m q q := «lemma:ray4» m q q (Or.inr (Or.inl h63)) h53
  have h66 : NE P Q := («lemma:NCdistinct» P Q R h45).1
  have h67 : RA P Q Q := «lemma:ray4» P Q Q (Or.inr (Or.inl h64)) h66
  have h68 : RA P X R := «lemma:ray4» P R X (Or.inr (Or.inr (h39))) h35
  have h69 : NC P R Q := («lemma:NCorder» P Q R h45).2.2.2.1
  have h70 : P = P := «cn:equalityreflexive» P
  have h71 : CO P R P := Or.inr (Or.inl h70)
  have h72 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h39)))))
  have h73 : NC P X Q := «lemma:NChelper» P R Q P X h69 h71 h72 h35
  have h74 : NC X P Q := («lemma:NCorder» P X Q h73).1
  have h75 : RA m x n := «lemma:ray5» m n x h37
  have h76 : EE P R m n := h48.1
  have h77 : EE Q P q m := h17
  have h78 : EE P Q m q := («lemma:congruenceflip» Q P q m h77).1
  have h79 : EE R Q n q := («lemma:congruenceflip» Q R q n h22).1
  have h80 : EA X P Q x m q := ⟨R, Q, n, q, h68, h67, h75, h65, h76, h78, h79, h74⟩
  have h81 : (EE X Q x q) ∧ (EA P X Q m x q) ∧ (EA P Q X m q x) := «proposition:04» P X m x Q q h40 h78 h80
  have h82 : EE X Q x q := h81.1
  have h83 : EA P X Q m x q := h81.2.1
  have h84 : EA P Q X m q x := h81.2.2
  have h85 : EA A B C m q x := «lemma:equalanglestransitive» A B C P Q X m q x h4 h84
  have h86 : EE P X m x := h40
  have h87 : EE P R m n := h48.1
  have h88 : BE P X R := h3.2.2
  have h89 : BE m x n := h60
  have h90 : EE X R x n := «lemma:differenceofparts» P X m x R n h86 h87 h88 h89
  have h91 : NC P X Q := h73
  have h92 : NE X Q := («lemma:NCdistinct» P X Q h91).2.1
  have h93 : NE x q := «axiom:nocollapse» X Q x q h92 h82
  have h94 : RA x q q := «lemma:ray4» x q q (Or.inr (Or.inl h63)) h93
  have h95 : RA X Q Q := «lemma:ray4» X Q Q (Or.inr (Or.inl h64)) h92
  have h96 : SU m x q q n := ⟨h94, h89⟩
  have h97 : SU P X Q Q R := ⟨h95, h88⟩
  have h98 : EA P X Q m x q := h81.2.1
  have h99 : EA Q X R q x n := «lemma:supplements» P X Q m x q Q R q n h98 h97 h96
  have h100 : EA R X Q n x q := «lemma:equalanglesflip» Q X R q x n h99
  have h101 : (EA R X Q n x q) ∧ (EE X R x n) ∧ (EE X Q x q) := ⟨h100, h90, h82⟩
  have h102 : (EE R Q n q) ∧ (EA X R Q x n q) ∧ (EA X Q R x q n) := «proposition:04» X R x n Q q h90 h82 h100
  have h103 : EA X Q R x q n := h102.2.2
  have h104 : EA D E F x q n := «lemma:equalanglestransitive» D E F X Q R x q n h5 h103
  have h105 : NC m q n := h33
  have h106 : TR m q n := h105
  have h107 : BE m x n := h60
  have h108 : RA q m p := «lemma:ray5» q p m h15
  have h109 : RA q n r := «lemma:ray5» q r n h20
  obtain ⟨y, h110⟩ := «lemma:crossbar» m q n x p r h106 h107 h108 h109
  have h111 : RA q x y := h110.1
  have h112 : BE p y r := h110.2
  have h113 : NE m x := («lemma:betweennotequal» m x n h107).2.1
  have h114 : NC m n q := («lemma:NCorder» q m n h52).2.1
  have h115 : CO m n x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h107)))))
  have h116 : CO m n m := Or.inr (Or.inl h24)
  have h117 : NC m x q := «lemma:NChelper» m n q m x h114 h116 h115 h113
  have h118 : NC m q x := («lemma:NCorder» m x q h117).2.2.2.1
  have h119 : RA q m m := «lemma:ray4» q m m (Or.inr (Or.inl h24)) h18
  have h120 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl h25)) h23
  have h121 : x = x := «cn:equalityreflexive» x
  have h122 : RA q y x := «lemma:ray5» q x y h111
  have h123 : NE q x := «lemma:raystrict» q y x h122
  have h124 : RA q x x := «lemma:ray4» q x x (Or.inr (Or.inl h121)) h123
  have h125 : EE q m q m := «cn:congruencereflexive» q m
  have h126 : EE q n q n := «cn:congruencereflexive» q n
  have h127 : EE m n m n := «cn:congruencereflexive» m n
  have h128 : RA q p m := «lemma:ray5» q m p h108
  have h129 : RA q r n := «lemma:ray5» q n r h109
  have h130 : RA q m m := h26
  have h131 : RA q x x := h124
  have h132 : RA q p m := h14.1
  have h133 : RA q y x := h122
  have h134 : EE m x m x := «cn:congruencereflexive» m x
  have h135 : NC m q x := h118
  have h136 : EE q m q m := «cn:congruencereflexive» q m
  have h137 : EE q x q x := «cn:congruencereflexive» q x
  have h138 : EA m q x p q y := ⟨m, x, m, x, h130, h131, h132, h133, h136, h137, h134, h135⟩
  have h139 : EE q n q n := «cn:congruencereflexive» q n
  have h140 : RA q r n := «lemma:ray5» q n r h109
  have h141 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl h25)) h23
  have h142 : NC m n q := h114
  have h143 : CO m n x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h107)))))
  have h144 : n = n := «cn:equalityreflexive» n
  have h145 : CO m n n := Or.inr (Or.inr (Or.inl h144))
  have h146 : NE x n := («lemma:betweennotequal» m x n h107).1
  have h147 : NC x n q := «lemma:NChelper» m n q x n h142 h143 h145 h146
  have h148 : NC x q n := («lemma:NCorder» x n q h147).2.2.2.1
  have h149 : RA q y x := «lemma:ray5» q x y h111
  have h150 : RA q r n := «lemma:ray5» q n r h109
  have h151 : EE x n x n := «cn:congruencereflexive» x n
  have h152 : EA x q n y q r := ⟨x, n, x, n, h131, h141, h149, h150, h137, h139, h151, h148⟩
  have h153 : EA A B C p q y := «lemma:equalanglestransitive» A B C m q x p q y h85 h138
  have h154 : EA D E F y q r := «lemma:equalanglestransitive» D E F x q n y q r h104 h152
  have h155 : AS A B C D E F p q r := ⟨y, h153, h154, h112⟩
  exact h155

end Euclid
