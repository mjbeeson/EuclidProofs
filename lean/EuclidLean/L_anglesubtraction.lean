import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_anglesumNC
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.Prop26A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesubtraction» (P Q R A B C p q r a b c : 𝕄) (h1 : AS P Q R A B C p q r) (h2 : AS P Q R a b c p q r) :
    EA A B C a b c := by
  obtain ⟨T, h3⟩ := id h1
  have h4 : EA P Q R p q T := h3.1
  have h5 : EA A B C T q r := h3.2.1
  have h6 : BE p T r := h3.2.2
  obtain ⟨t, h7⟩ := id h2
  have h8 : EA P Q R p q t := h7.1
  have h9 : EA a b c t q r := h7.2.1
  have h10 : BE p t r := h7.2.2
  have h11 : NE p t := («lemma:betweennotequal» p t r h10).2.1
  have h12 : NE p T := («lemma:betweennotequal» p T r h6).2.1
  have h13 : RA p t r := «lemma:ray4» p r t (Or.inr (Or.inr (h10))) h11
  have h14 : RA p T r := «lemma:ray4» p r T (Or.inr (Or.inr (h6))) h12
  have h15 : q = q := «cn:equalityreflexive» q
  have h16 : NC p q r := «lemma:anglesumNC» P Q R a b c p q r h2
  have h17 : NE p q := («lemma:NCdistinct» p q r h16).1
  have h18 : RA p q q := «lemma:ray4» p q q (Or.inr (Or.inl h15)) h17
  have h19 : RA p t r := «lemma:ray4» p r t (Or.inr (Or.inr (h10))) h11
  have h20 : RA p T r := «lemma:ray4» p r T (Or.inr (Or.inr (h6))) h12
  have h21 : NC p q t := «lemma:equalanglesNC» P Q R p q t h8
  have h22 : NC q p t := («lemma:NCorder» p q t h21).1
  have h23 : EE p r p r := «cn:congruencereflexive» p r
  have h24 : EE q r q r := «cn:congruencereflexive» q r
  have h25 : EE p q p q := «cn:congruencereflexive» p q
  have h26 : EA q p t q p T := ⟨q, r, q, r, h18, h19, h18, h20, h25, h23, h24, h22⟩
  have h27 : NC p q r := «lemma:anglesumNC» P Q R a b c p q r h2
  have h28 : NE q p := («lemma:NCdistinct» q p t h22).1
  have h29 : EA p q t P Q R := «lemma:equalanglessymmetric» P Q R p q t h8
  have h30 : EA p q t p q T := «lemma:equalanglestransitive» p q t P Q R p q T h29 h4
  have h31 : EE q p q p := «cn:congruencereflexive» q p
  have h32 : TR q p t := h22
  have h33 : NC p q T := «lemma:equalanglesNC» p q t p q T h30
  have h34 : NC T q p := («lemma:NCorder» p q T h33).2.2.2.2
  have h35 : NC t q p := («lemma:NCorder» q p t h22).2.2.1
  have h36 : r = r := «cn:equalityreflexive» r
  have h37 : NE p r := («lemma:NCdistinct» p q r h27).2.2.1
  have h38 : RA p r r := «lemma:ray4» p r r (Or.inr (Or.inl h36)) h37
  have h39 : NC q p T := («lemma:NCorder» p q T h33).1
  have h40 : EA q p t q p r := ⟨q, r, q, r, h18, h19, h18, h38, h25, h23, h24, h22⟩
  have h41 : EA q p T q p r := ⟨q, r, q, r, h18, h20, h18, h38, h25, h23, h24, h39⟩
  have h42 : EA q p r q p T := «lemma:equalanglessymmetric» q p T q p r h41
  have h43 : EA q p t q p T := «lemma:equalanglestransitive» q p t q p r q p T h40 h42
  have h44 : TR T q p := h34
  have h45 : TR t q p := h35
  have h46 : EA t q p T q p := «lemma:equalanglesflip» p q t p q T h30
  have h47 : EE t p T p := («proposition:26A» t q p T q p h45 h44 h46 h43 h31).2.1
  have h48 : EE p t p T := («lemma:congruenceflip» t p T p h47).1
  have h49 : RA p r t := «lemma:ray4» p t r (Or.inl h10) h37
  have h50 : RA p r T := «lemma:ray4» p T r (Or.inl h6) h37
  have h51 : t = T := «lemma:layoffunique» p r t T h49 h50 h48
  have h52 : EA A B C t q r := by subst h51; exact h5
  have h53 : EA t q r a b c := «lemma:equalanglessymmetric» a b c t q r h9
  have h54 : EA A B C a b c := «lemma:equalanglestransitive» A B C t q r a b c h52 h53
  exact h54

end Euclid
