import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.Prop05
import EuclidAuto.Prop16
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insideisosceles» (E G C Q : 𝕄) (h1 : TR E G C) (h2 : EE E G E C) (h3 : BE G Q C) :
    LT E Q E C := by
  have h5 : NC E G C := h1
  have h8 : CO G C G := Or.inr (Or.inl (show G = G by bk))
  have h9 : CO G Q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h12 : NC G Q E := «lemma:NChelper» G C E G Q (by bk) h8 (by bk) (by bk)
  have h14 : TR E G Q := (show NC E G Q by bk)
  have h16 : AO Q G E E Q C := («proposition:16» E G Q C h14 h3).2
  have h17 : NC E G C := h1
  have h19 : TR E G C := (show NC E G C by bk)
  have h20 : IS E G C := ⟨h19, h2⟩
  have h21 : EA E G C E C G := «proposition:05» E G C h20
  have h26 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h29 : RA C G Q := «lemma:ray4» C Q G (Or.inl (show BE C Q G by bk)) (by bk)
  have h30 : EA E C G E C Q := «lemma:equalangleshelper» E C G E C G E Q (by bk) h26 h29
  have h31 : EA E G C E C Q := «lemma:equalanglestransitive» E G C E C G E C Q h21 h30
  have h34 : EA C G E E C Q := «lemma:equalanglestransitive» C G E E G C E C Q (by bk) h31
  have h38 : RA G Q C := «lemma:ray4» G C Q (Or.inr (Or.inr (h3))) (by bk)
  have h41 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h42 : EA Q G E C G E := «lemma:equalangleshelper» Q G E Q G E C E (by bk) h38 h41
  have h43 : EA Q G E E C Q := «lemma:equalanglestransitive» Q G E C G E E C Q h42 h34
  have h45 : AO E C Q E Q C := «lemma:angleorderrespectscongruence2» Q G E E Q C E C Q h16 (by bk)
  have h46 : NC E C Q := «lemma:equalanglesNC» Q G E E C Q h43
  have h50 : TR E Q C := (show NC E Q C by bk)
  have h51 : AO Q C E E Q C := «lemma:angleorderrespectscongruence2» E C Q E Q C Q C E h45 (by bk)
  have h52 : LT E Q E C := «proposition:19» E Q C h50 h51
  exact h52

end Euclid
