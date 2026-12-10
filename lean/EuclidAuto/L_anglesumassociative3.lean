import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumassociative3» (D E F G H J p q t A B C a b d : 𝕄) (h1 : AS D E F G H J p q t) (h2 : AS A B C p q t a b d) :
    ∃ U V W, AS A B C D E F U V W := by
  obtain ⟨r, h3⟩ := id h1
  obtain ⟨c, h7⟩ := id h2
  have h12 : NC a b c := «lemma:equalanglesNC» A B C a b c (by bk)
  have h15 : NC p q r := «lemma:equalanglesNC» D E F p q r (by bk)
  obtain ⟨P, h17⟩ := «lemma:layoff» b c q p (by bk) (by bk)
  have h21 : NC r q t := «lemma:equalanglesNC» G H J r q t (by bk)
  have h24 : NC c b d := «lemma:equalanglesNC» p q t c b d (by bk)
  obtain ⟨T, h26⟩ := «lemma:layoff» b d q t (by bk) (by bk)
  have h30 : NC c b d := «lemma:equalanglesNC» p q t c b d (by bk)
  have h32 : CO b c P := «lemma:rayimpliescollinear» b c P (by bk)
  have h34 : CO b c b := Or.inr (Or.inl (show b = b by bk))
  have h35 : NE b P := «lemma:raystrict» b c P (by bk)
  have h36 : NC b P d := «lemma:NChelper» b c d b P (by bk) h34 h32 h35
  have h38 : CO b d T := «lemma:rayimpliescollinear» b d T (by bk)
  have h39 : CO b d b := Or.inr (Or.inl (show b = b by bk))
  have h40 : NE b T := «lemma:raystrict» b d T (by bk)
  have h41 : NC b T P := «lemma:NChelper» b d P b T (by bk) h39 h38 h40
  obtain ⟨R, h45⟩ := «lemma:layoff» P T p r (by bk) (by bk)
  have h52 : RA b P c := «lemma:ray5» b c P (by bk)
  have h53 : RA b T d := «lemma:ray5» b d T (by bk)
  have h56 : EA c b d P b T := «lemma:equalangleshelper» c b d c b d P T (by bk) (by bk) (by bk)
  have h58 : EA P b T p q t := «lemma:equalanglestransitive» P b T c b d p q t (by bk) (by bk)
  have h60 : NC P b T := «lemma:equalanglesNC» p q t P b T (by bk)
  have h61 : TR P b T := h60
  have h62 : EE P T p t := («proposition:04» b P q p T t (by bk) (by bk) h58).1
  have h66 : LT P R p t := ⟨r, (show BE p r t by bk), (show EE p r P R by bk)⟩
  have h68 : LT P R P T := «lemma:lessthancongruence» P R p t P T h66 (by bk)
  have h69 : RA P R T := «lemma:ray5» P T R (by bk)
  have h70 : BE P R T := «lemma:lessthanbetween» P R T h68 h69
  have h72 : TR P b T := (show NC P b T by bk)
  have h73 : RA b P c := «lemma:ray5» b c P (by bk)
  have h74 : RA b T d := «lemma:ray5» b d T (by bk)
  obtain ⟨e, h75⟩ := «lemma:crossbar» P b T R c d h72 h70 h73 h74
  have h79 : BE a c e := «axiom:innertransitivity» a c d e (by bk) (by bk)
  have h83 : RA b c c := «lemma:ray4» b c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
  have h84 : NC p q r := «lemma:equalanglesNC» D E F p q r (by bk)
  have h88 : RA q p p := «lemma:ray4» q p p (Or.inr (Or.inl (show p = p by bk))) (by bk)
  have h90 : RA q r r := «lemma:ray4» q r r (Or.inr (Or.inl (show r = r by bk))) (by bk)
  have h92 : RA b P P := «lemma:ray4» b P P (Or.inr (Or.inl (show P = P by bk))) h35
  have h96 : CO P T R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h70)))))
  have h97 : CO P T P := Or.inr (Or.inl (show P = P by bk))
  have h98 : NC P R b := «lemma:NChelper» P T b P R (by bk) h97 h96 (by bk)
  have h100 : RA b R R := «lemma:ray4» b R R (Or.inr (Or.inl (show R = R by bk))) (by bk)
  have h108 : RA P T T := «lemma:ray4» P T T (Or.inr (Or.inl (show T = T by bk))) (by bk)
  have h111 : RA P b b := «lemma:ray4» P b b (Or.inr (Or.inl (show b = b by bk))) (by bk)
  have h113 : RA p t t := «lemma:ray4» p t t (Or.inr (Or.inl (show t = t by bk))) (by bk)
  have h115 : RA p q q := «lemma:ray4» p q q (Or.inr (Or.inl (show q = q by bk))) (by bk)
  have h116 : NC p q t := «lemma:anglesumNC» D E F G H J p q t h1
  have h119 : EA q p t b P T := ⟨q, t, b, T, h115, h113, h111, h108, (show EE p q P b by bk), (show EE p t P T by bk), (show EE q t b T by bk), (show NC q p t by bk)⟩
  have h120 : NC b P T := «lemma:equalanglesNC» q p t b P T h119
  have h125 : RA p t r := «lemma:ray4» p r t (Or.inl (show BE p r t by bk)) (by bk)
  have h126 : EA q p t q p r := «lemma:equalangleshelper» q p t q p t q r (by bk) h115 h125
  have h128 : EA q p r b P T := «lemma:equalanglestransitive» q p r q p t b P T (by bk) h119
  have h129 : RA P b b := «lemma:ray4» P b b (Or.inr (Or.inl (show b = b by bk))) (by bk)
  have h130 : RA P T R := «lemma:ray4» P R T (Or.inl h70) (by bk)
  have h132 : EA b P T b P R := «lemma:equalangleshelper» b P T b P T b R (by bk) h129 h130
  have h133 : EA q p r b P R := «lemma:equalanglestransitive» q p r b P T b P R h128 h132
  have h134 : EE q r b R := («proposition:04» p q P b r R (by bk) (by bk) h133).1
  have h135 : EA p q r P b R := ⟨p, r, P, R, h88, h90, h92, h100, (show EE q p b P by bk), h134, (show EE p r P R by bk), h84⟩
  have h136 : EA p q r c b e := «lemma:equalangleshelper» p q r P b R c e h135 h73 (by bk)
  have h137 : EA D E F c b e := «lemma:equalanglestransitive» D E F p q r c b e (by bk) h136
  have h138 : AS A B C D E F a b e := ⟨c, (show EA A B C a b c by bk), h137, h79⟩
  exact ⟨a, b, e, h138⟩

end Euclid
