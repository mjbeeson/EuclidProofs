import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_crossbar
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_raystrict
import EuclidAuto.L_supplements
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleaddition2» (A B C D E F P Q R p q r : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA P Q R p q r) :
    AS A B C D E F p q r := by
  obtain ⟨X, h3⟩ := id h1
  have h8 : NC P Q R := «lemma:equalanglesNC» p q r P Q R (by bk)
  have h10 : NC p q r := «lemma:equalanglesNC» P Q R p q r h2
  obtain ⟨m, h14⟩ := «lemma:layoff» q p Q P (by bk) (by bk)
  have h18 : NE q m := «axiom:nocollapse» Q P q m (by bk) (by bk)
  obtain ⟨n, h19⟩ := «lemma:layoff» q r Q R (by bk) (by bk)
  have h23 : NE q n := «axiom:nocollapse» Q R q n (by bk) (by bk)
  have h26 : RA q m m := «lemma:ray4» q m m (Or.inr (Or.inl (show m = m by bk))) h18
  have h27 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl (show n = n by bk))) h23
  have h32 : EA p q r m q n := ⟨m, n, m, n, (show RA q p m by bk), (show RA q r n by bk), h26, h27, (show EE q m q m by bk), (show EE q n q n by bk), (show EE m n m n by bk), h10⟩
  have h33 : NC m q n := «lemma:equalanglesNC» p q r m q n h32
  obtain ⟨x, h36⟩ := «lemma:layoff» m n P X (by bk) (by bk)
  have h43 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h44 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl (show R = R by bk))) (by bk)
  have h45 : NC P Q R := «lemma:equalanglesNC» p q r P Q R (by bk)
  have h46 : EA P Q R m q n := «lemma:equalanglestransitive» P Q R p q r m q n h2 h32
  have h48 : (EE P R m n) ∧ (EA Q P R q m n) ∧ (EA Q R P q n m) := «proposition:04» Q P q m R n (by bk) (by bk) h46
  have h52 : NC q m n := «lemma:equalanglesNC» Q P R q m n (by bk)
  have h55 : LT P X P R := ⟨X, (show BE P X R by bk), (show EE P X P X by bk)⟩
  have h57 : LT P X m n := «lemma:lessthancongruence» P X P R m n h55 (by bk)
  have h58 : LT m x m n := «lemma:lessthancongruence2» P X m n m x h57 (by bk)
  have h59 : RA m x n := «lemma:ray5» m n x (by bk)
  have h60 : BE m x n := «lemma:lessthanbetween» m x n h58 h59
  have h61 : EA R P Q n m q := «lemma:equalanglesflip» Q P R q m n (by bk)
  have h62 : RA P X R := «lemma:ray4» P R X (Or.inr (Or.inr ((show BE P X R by bk)))) (by bk)
  have h65 : RA m q q := «lemma:ray4» m q q (Or.inr (Or.inl (show q = q by bk))) (by bk)
  have h67 : RA P Q Q := «lemma:ray4» P Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h68 : RA P X R := «lemma:ray4» P R X (Or.inr (Or.inr ((show BE P X R by bk)))) (by bk)
  have h71 : CO P R P := Or.inr (Or.inl (show P = P by bk))
  have h72 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P X R by bk))))))
  have h73 : NC P X Q := «lemma:NChelper» P R Q P X (by bk) h71 h72 (by bk)
  have h75 : RA m x n := «lemma:ray5» m n x (by bk)
  have h80 : EA X P Q x m q := ⟨R, Q, n, q, h68, h67, h75, h65, (show EE P R m n by bk), (show EE P Q m q by bk), (show EE R Q n q by bk), (show NC X P Q by bk)⟩
  have h81 : (EE X Q x q) ∧ (EA P X Q m x q) ∧ (EA P Q X m q x) := «proposition:04» P X m x Q q (by bk) (by bk) h80
  have h85 : EA A B C m q x := «lemma:equalanglestransitive» A B C P Q X m q x (by bk) (by bk)
  have h90 : EE X R x n := «lemma:differenceofparts» P X m x R n (by bk) (by bk) (by bk) (by bk)
  have h93 : NE x q := «axiom:nocollapse» X Q x q (by bk) (by bk)
  have h94 : RA x q q := «lemma:ray4» x q q (Or.inr (Or.inl (show q = q by bk))) h93
  have h95 : RA X Q Q := «lemma:ray4» X Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h96 : SU m x q q n := ⟨h94, (show BE m x n by bk)⟩
  have h97 : SU P X Q Q R := ⟨h95, (show BE P X R by bk)⟩
  have h99 : EA Q X R q x n := «lemma:supplements» P X Q m x q Q R q n (by bk) h97 h96
  have h100 : EA R X Q n x q := «lemma:equalanglesflip» Q X R q x n h99
  have h102 : (EE R Q n q) ∧ (EA X R Q x n q) ∧ (EA X Q R x q n) := «proposition:04» X R x n Q q h90 (by bk) h100
  have h104 : EA D E F x q n := «lemma:equalanglestransitive» D E F X Q R x q n (by bk) (by bk)
  have h106 : TR m q n := (show NC m q n by bk)
  have h108 : RA q m p := «lemma:ray5» q p m (by bk)
  have h109 : RA q n r := «lemma:ray5» q r n (by bk)
  obtain ⟨y, h110⟩ := «lemma:crossbar» m q n x p r h106 (by bk) h108 h109
  have h115 : CO m n x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE m x n by bk))))))
  have h116 : CO m n m := Or.inr (Or.inl (show m = m by bk))
  have h117 : NC m x q := «lemma:NChelper» m n q m x (by bk) h116 h115 (by bk)
  have h119 : RA q m m := «lemma:ray4» q m m (Or.inr (Or.inl (show m = m by bk))) h18
  have h120 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl (show n = n by bk))) h23
  have h122 : RA q y x := «lemma:ray5» q x y (by bk)
  have h123 : NE q x := «lemma:raystrict» q y x h122
  have h124 : RA q x x := «lemma:ray4» q x x (Or.inr (Or.inl (show x = x by bk))) h123
  have h128 : RA q p m := «lemma:ray5» q m p h108
  have h129 : RA q r n := «lemma:ray5» q n r h109
  have h138 : EA m q x p q y := ⟨m, x, m, x, (show RA q m m by bk), (show RA q x x by bk), (show RA q p m by bk), (show RA q y x by bk), (show EE q m q m by bk), (show EE q x q x by bk), (show EE m x m x by bk), (show NC m q x by bk)⟩
  have h140 : RA q r n := «lemma:ray5» q n r h109
  have h141 : RA q n n := «lemma:ray4» q n n (Or.inr (Or.inl (show n = n by bk))) h23
  have h143 : CO m n x := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE m x n by bk))))))
  have h145 : CO m n n := Or.inr (Or.inr (Or.inl (show n = n by bk)))
  have h147 : NC x n q := «lemma:NChelper» m n q x n (by bk) h143 h145 (by bk)
  have h149 : RA q y x := «lemma:ray5» q x y (by bk)
  have h150 : RA q r n := «lemma:ray5» q n r h109
  have h152 : EA x q n y q r := ⟨x, n, x, n, (show RA q x x by bk), h141, h149, h150, (show EE q x q x by bk), (show EE q n q n by bk), (show EE x n x n by bk), (show NC x q n by bk)⟩
  have h153 : EA A B C p q y := «lemma:equalanglestransitive» A B C m q x p q y h85 h138
  have h154 : EA D E F y q r := «lemma:equalanglestransitive» D E F x q n y q r h104 h152
  have h155 : AS A B C D E F p q r := ⟨y, h153, h154, (show BE p y r by bk)⟩
  exact h155

end Euclid
