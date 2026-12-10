import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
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

theorem «lemma:outsideisosceles» (E B D P : 𝕄) (h1 : TR E B D) (h2 : EE E B E D) (h3 : BE P B D) :
    LT E D E P := by
  have h5 : NC E B D := h1
  have h9 : CO D B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h10 : CO D B P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D B P by bk)))))
  have h13 : NC P B E := «lemma:NChelper» D B E P B (by bk) h10 h9 (by bk)
  have h15 : TR E P B := (show NC E P B by bk)
  have h16 : AO B P E E B D := («proposition:16» E P B D h15 h3).2
  have h18 : AO B P E D B E := «lemma:angleorderrespectscongruence» B P E E B D D B E h16 (by bk)
  have h20 : TR E B D := (show NC E B D by bk)
  have h21 : IS E B D := ⟨h20, h2⟩
  have h22 : EA E B D E D B := «proposition:05» E B D h21
  have h24 : EA D B E E D B := «lemma:equalanglestransitive» D B E E B D E D B (by bk) h22
  have h26 : AO B P E E D B := «lemma:angleorderrespectscongruence» B P E D B E E D B h18 (by bk)
  have h31 : RA P B D := «lemma:ray4» P D B (Or.inr (Or.inr ((show BE P B D by bk)))) (by bk)
  have h34 : RA P E E := «lemma:ray4» P E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h35 : EA B P E D P E := «lemma:equalangleshelper» B P E B P E D E (by bk) h31 h34
  have h38 : CO D B D := Or.inr (Or.inl (show D = D by bk))
  have h39 : CO D B P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D B P by bk)))))
  have h41 : NC D P E := «lemma:NChelper» D B E D P (by bk) h38 h39 (by bk)
  have h43 : AO D P E E D B := «lemma:angleorderrespectscongruence2» B P E E D B D P E h26 (by bk)
  have h46 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h48 : RA D B P := «lemma:ray4» D P B (Or.inr (Or.inr ((show BE D B P by bk)))) (by bk)
  have h49 : EA E D B E D P := «lemma:equalangleshelper» E D B E D B E P (by bk) h46 h48
  have h51 : AO D P E E D P := «lemma:angleorderrespectscongruence» D P E E D B E D P h43 (by bk)
  have h53 : TR E D P := (show NC E D P by bk)
  have h54 : LT E D E P := «proposition:19» E D P h53 h51
  exact h54

end Euclid
