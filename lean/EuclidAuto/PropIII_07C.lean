import EuclidAuto.Basic
import EuclidAuto.L_3_6c
import EuclidAuto.L_3_7a
import EuclidAuto.L_NChelper
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oncircle
import EuclidAuto.L_ray4
import EuclidAuto.L_together
import EuclidAuto.L_togethersubtract
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07C» (J E D A F B : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : ON A J) (h5 : ON B J) (h6 : NC A D B) :
    (LT F B F A) ∧ (LT F D F B) ∧ (LT F D F A) := by
  have h7 : BE A E F := «lemma:3.6c» A E D F h2 h3
  have h8 : RA E D F := ⟨A, h7, h2⟩
  have h10 : NE E B := «lemma:centernotoncircle» J E E D B h1 h5
  have h11 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) h10
  have h12 : RA E D F := ⟨A, h7, h2⟩
  have h20 : NC D E B := by
    have hf : (CO D E B) → False := by
      intro h13
      have h15 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h18 : CO D B A := «lemma:collinear4» E D B A (by bk) (by bk) (by bk)
      exact nc_co_false h6 (show CO A D B by bk)
    exact nc_of_not_co hf
  have h21 : CO E F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h24 : CO D E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h27 : NC F E B := «lemma:NChelper» D E B F E h20 (by bk) h24 (by bk)
  have h29 : TR E B F := (show NC E B F by bk)
  have h30 : TG B E E F B F := «proposition:20» E B F h29
  have h34 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h4
  have h35 : EE E B E D := «lemma:oncircle» J E E D B h1 (by bk) h5
  have h37 : EE E A E B := «lemma:congruencetransitive» E A E D E B h34 (by bk)
  have h41 : LT B F A F := («lemma:together» B E E F B F A E F B F h30 (by bk) (by bk) h7 (by bk)).1
  have h43 : LT F B A F := «lemma:lessthancongruence2» B F A F F B h41 (by bk)
  have h46 : LT F B F A := «lemma:lessthancongruence» F B A F F A h43 (by bk)
  have h49 : TR E F B := (show NC E F B by bk)
  have h53 : BE A F D := «lemma:3.7a» A E F D h7 (by bk)
  have h54 : TR F E B := h27
  have h55 : TG E F F B E B := «proposition:20» F E B h54
  have h56 : EE E B E D := «lemma:oncircle» J E E D B h1 (by bk) h5
  have h57 : LT F D F B := «lemma:togethersubtract» E F B D h55 h56 (by bk)
  have h59 : LT F D F A := «lemma:lessthantransitive» F D F B F A h57 (by bk)
  exact (show (LT F B F A) ∧ (LT F D F B) ∧ (LT F D F A) by bk)

end Euclid
