import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_ray5
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equaltorightisright» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : EA a b c A B C) :
    RR a b c := by
  obtain ⟨E, F, e, f, h4⟩ := (show EA A B C a b c by bk)
  have h12 : RR A B F := «lemma:8.3» A B C F h1 (by bk)
  have h13 : RR F B A := «lemma:8.2» A B F h12
  have h14 : RR F B E := «lemma:8.3» F B A E h13 (by bk)
  have h15 : RR E B F := «lemma:8.2» F B E h14
  have h16 : NE B E := «lemma:raystrict» B A E (by bk)
  obtain ⟨W, h18⟩ := id h15
  have h23 : NE b e := «axiom:nocollapse» B E b e h16 (by bk)
  obtain ⟨w, h25⟩ := «lemma:extension» e b e b (by bk) (by bk)
  have h28 : EE e b E B := («lemma:doublereverse» B E b e (by bk)).1
  have h29 : EE b w E B := «lemma:congruencetransitive» b w e b E B (by bk) h28
  have h31 : EE b w B W := «lemma:congruencetransitive» b w E B B W h29 (by bk)
  have h34 : EE e w E W := «cn:sumofparts» e b E B w W h28 h31 (by bk) (by bk)
  have h35 : EE f w F W := «axiom:5-line» b w B W e f E F h31 (by bk) (by bk) (by bk) (by bk) h28
  have h36 : EE e b B W := «lemma:congruencetransitive» e b E B B W h28 (by bk)
  have h38 : EE e b b w := «lemma:congruencetransitive» e b B W b w h36 (by bk)
  have h40 : EE e f W F := «lemma:congruencetransitive» e f E F W F (by bk) (by bk)
  have h41 : EE W F w f := («lemma:doublereverse» f w F W h35).1
  have h42 : EE e f w f := «lemma:congruencetransitive» e f W F w f h40 h41
  have h43 : NE b f := «lemma:raystrict» b c f (by bk)
  have h45 : RR e b f := ⟨w, (show BE e b w by bk), (show EE e b w b by bk), h42, h43⟩
  have h46 : RA b f c := «lemma:ray5» b c f (by bk)
  have h47 : RR e b c := «lemma:8.3» e b f c h45 h46
  have h48 : RR c b e := «lemma:8.2» e b c h47
  have h49 : RA b e a := «lemma:ray5» b a e (by bk)
  have h50 : RR c b a := «lemma:8.3» c b e a h48 h49
  have h51 : RR a b c := «lemma:8.2» c b a h50
  exact h51

end Euclid
