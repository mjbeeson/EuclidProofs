import EuclidAuto.Basic
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_extensionunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray4
import EuclidAuto.Prop20
import EuclidAuto.Prop24
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08A» (J M A D E F : 𝕄) (h1 : CI J M M A) (h2 : BE D M A) (h3 : OC D J) (h4 : EE M A M E) (h5 : EE M A M F) (h6 : CR F M E D) (h7 : NC D M E) (h8 : NC D M F) :
    (LT E D A D) ∧ (LT F D E D) := by
  obtain ⟨Q, h9⟩ := id h6
  have h14 : EE M E M F := «lemma:congruencetransitive» M E M A M F (by bk) h5
  have h19 : RA M D D := «lemma:ray4» M D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h23 : RA M F Q := «lemma:ray4» M Q F (Or.inl (show BE M Q F by bk)) (by bk)
  have h26 : NE M E := «axiom:nocollapse» M A M E (by bk) h4
  have h28 : RA M E E := «lemma:ray4» M E E (Or.inr (Or.inl (show E = E by bk))) h26
  have h30 : EA D M F D M Q := «lemma:equalangleshelper» D M F D M F D Q (by bk) h19 h23
  have h32 : AO D M F D M E := ⟨D, Q, E, (show BE D Q E by bk), h19, h28, h30⟩
  have h35 : AO F M D D M E := «lemma:angleorderrespectscongruence2» D M F D M E F M D h32 (by bk)
  have h38 : AO F M D E M D := «lemma:angleorderrespectscongruence» F M D D M E E M D h35 (by bk)
  have h40 : TR M D E := (show NC M D E by bk)
  have h41 : TG D M M E D E := «proposition:20» M D E h40
  obtain ⟨X, h42⟩ := id h41
  have h47 : EE M A M X := «lemma:congruencetransitive» M A M E M X h4 (by bk)
  have h48 : A = X := «lemma:extensionunique» D M A X h2 (by bk) h47
  have h49 : LT D E D A := by have hr := (show LT D E D X by bk); subst h48; exact hr
  have h50 : EE D E E D := «cn:equalityreverse» D E
  have h51 : LT E D D A := «lemma:lessthancongruence2» D E D A E D h49 h50
  have h52 : EE D A A D := «cn:equalityreverse» D A
  have h53 : LT E D A D := «lemma:lessthancongruence» E D D A A D h51 h52
  have h55 : TR M E D := (show NC M E D by bk)
  have h57 : TR M F D := (show NC M F D by bk)
  have h59 : LT F D E D := «proposition:24» M E D M F D h55 h57 h14 (by bk) h38
  exact (show (LT E D A D) ∧ (LT F D E D) by bk)

end Euclid
