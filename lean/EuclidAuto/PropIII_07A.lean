import EuclidAuto.Basic
import EuclidAuto.L_3_6c
import EuclidAuto.L_3_7a
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oncircle
import EuclidAuto.L_ray4
import EuclidAuto.L_together
import EuclidAuto.L_togethersubtract
import EuclidAuto.Prop20
import EuclidAuto.Prop24
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07A» (J E D A F B C : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : ON A J) (h5 : ON B J) (h6 : ON C J) (h7 : AO D E C D E B) :
    (LT F D F C) ∧ (LT F C F B) ∧ (LT F B F A) ∧ (LT F D F A) := by
  have h8 : (NC D E C) ∧ (NC D E B) := «lemma:angleorderNC» D E C D E B h7
  have h11 : BE A E F := «lemma:3.6c» A E D F h2 h3
  have h12 : RA E D F := ⟨A, h11, h2⟩
  have h16 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h19 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h22 : EA D E C F E C := «lemma:equalangleshelper» D E C D E C F C (by bk) h12 h19
  have h23 : RA E D F := ⟨A, h11, h2⟩
  have h24 : EA D E B F E B := «lemma:equalangleshelper» D E B D E B F B (by bk) h23 h16
  have h26 : AO D E C F E B := «lemma:angleorderrespectscongruence» D E C D E B F E B h7 (by bk)
  have h28 : AO F E C F E B := «lemma:angleorderrespectscongruence2» D E C F E B F E C h26 (by bk)
  have h30 : CO E F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h33 : CO D E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h36 : NC F E B := «lemma:NChelper» D E B F E (by bk) (by bk) h33 (by bk)
  have h38 : TR E B F := (show NC E B F by bk)
  have h39 : TG B E E F B F := «proposition:20» E B F h38
  have h43 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h4
  have h44 : EE E B E D := «lemma:oncircle» J E E D B h1 (by bk) h5
  have h46 : EE E A E B := «lemma:congruencetransitive» E A E D E B h43 (by bk)
  have h50 : LT B F A F := («lemma:together» B E E F B F A E F B F h39 (by bk) (by bk) h11 (by bk)).1
  have h52 : LT F B A F := «lemma:lessthancongruence2» B F A F F B h50 (by bk)
  have h55 : LT F B F A := «lemma:lessthancongruence» F B A F F A h52 (by bk)
  have h57 : EE E C E D := «lemma:oncircle» J E E D C h1 (by bk) h6
  have h59 : EE E B E C := «lemma:congruencetransitive» E B E D E C h44 (by bk)
  have h61 : NC F E C := «lemma:NChelper» D E C F E (by bk) (by bk) h33 (by bk)
  have h63 : TR E F B := (show NC E F B by bk)
  have h66 : TR E F C := (show NC E F C by bk)
  have h70 : LT F C F B := «proposition:24» E F B E F C h63 h66 (by bk) (by bk) (by bk)
  have h71 : TR F E C := h61
  have h72 : TG E F F C E C := «proposition:20» F E C h71
  have h73 : EE E C E D := «lemma:oncircle» J E E D C h1 (by bk) h6
  have h74 : LT F D F C := «lemma:togethersubtract» E F C D h72 h73 h3
  have h77 : BE A F D := «lemma:3.7a» A E F D h11 (by bk)
  have h81 : LT F D F B := «lemma:lessthantransitive» F D F C F B (by bk) (by bk)
  have h82 : LT F D F A := «lemma:lessthantransitive» F D F B F A h81 (by bk)
  exact (show (LT F D F C) ∧ (LT F C F B) ∧ (LT F B F A) ∧ (LT F D F A) by bk)

end Euclid
