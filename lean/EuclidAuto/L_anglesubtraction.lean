import EuclidAuto.Basic
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.Prop26A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesubtraction» (P Q R A B C p q r a b c : 𝕄) (h1 : AS P Q R A B C p q r) (h2 : AS P Q R a b c p q r) :
    EA A B C a b c := by
  obtain ⟨T, h3⟩ := id h1
  obtain ⟨t, h7⟩ := id h2
  have h13 : RA p t r := «lemma:ray4» p r t (Or.inr (Or.inr ((show BE p t r by bk)))) (by bk)
  have h14 : RA p T r := «lemma:ray4» p r T (Or.inr (Or.inr ((show BE p T r by bk)))) (by bk)
  have h16 : NC p q r := «lemma:anglesumNC» P Q R a b c p q r h2
  have h18 : RA p q q := «lemma:ray4» p q q (Or.inr (Or.inl (show q = q by bk))) (by bk)
  have h19 : RA p t r := «lemma:ray4» p r t (Or.inr (Or.inr ((show BE p t r by bk)))) (by bk)
  have h20 : RA p T r := «lemma:ray4» p r T (Or.inr (Or.inr ((show BE p T r by bk)))) (by bk)
  have h21 : NC p q t := «lemma:equalanglesNC» P Q R p q t (by bk)
  have h26 : EA q p t q p T := ⟨q, r, q, r, h18, h19, h18, h20, (show EE p q p q by bk), (show EE p r p r by bk), (show EE q r q r by bk), (show NC q p t by bk)⟩
  have h27 : NC p q r := «lemma:anglesumNC» P Q R a b c p q r h2
  have h30 : EA p q t p q T := «lemma:equalanglestransitive» p q t P Q R p q T (by bk) (by bk)
  have h32 : TR q p t := (show NC q p t by bk)
  have h33 : NC p q T := «lemma:equalanglesNC» p q t p q T h30
  have h38 : RA p r r := «lemma:ray4» p r r (Or.inr (Or.inl (show r = r by bk))) (by bk)
  have h40 : EA q p t q p r := ⟨q, r, q, r, h18, h19, h18, h38, (show EE p q p q by bk), (show EE p r p r by bk), (show EE q r q r by bk), (show NC q p t by bk)⟩
  have h41 : EA q p T q p r := ⟨q, r, q, r, h18, h20, h18, h38, (show EE p q p q by bk), (show EE p r p r by bk), (show EE q r q r by bk), (show NC q p T by bk)⟩
  have h43 : EA q p t q p T := «lemma:equalanglestransitive» q p t q p r q p T h40 (by bk)
  have h44 : TR T q p := (show NC T q p by bk)
  have h45 : TR t q p := (show NC t q p by bk)
  have h46 : EA t q p T q p := «lemma:equalanglesflip» p q t p q T h30
  have h47 : EE t p T p := («proposition:26A» t q p T q p h45 h44 h46 h43 (by bk)).2.1
  have h49 : RA p r t := «lemma:ray4» p t r (Or.inl (show BE p t r by bk)) (by bk)
  have h50 : RA p r T := «lemma:ray4» p T r (Or.inl (show BE p T r by bk)) (by bk)
  have h51 : t = T := «lemma:layoffunique» p r t T h49 h50 (by bk)
  have h52 : EA A B C t q r := by have hr := (show EA A B C T q r by bk); subst h51; exact hr
  have h54 : EA A B C a b c := «lemma:equalanglestransitive» A B C t q r a b c h52 (by bk)
  exact h54

end Euclid
