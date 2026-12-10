import EuclidLean.Basic
import EuclidLean.L_3_6c
import EuclidLean.L_3_7a
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oncircle
import EuclidLean.L_ray4
import EuclidLean.L_together
import EuclidLean.L_togethersubtract
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07C» (J E D A F B : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : ON A J) (h5 : ON B J) (h6 : NC A D B) :
    (LT F B F A) ∧ (LT F D F B) ∧ (LT F D F A) := by
  have h7 : BE A E F := «lemma:3.6c» A E D F h2 h3
  have h8 : RA E D F := ⟨A, h7, h2⟩
  have h9 : B = B := «cn:equalityreflexive» B
  have h10 : NE E B := «lemma:centernotoncircle» J E E D B h1 h5
  have h11 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h9)) h10
  have h12 : RA E D F := ⟨A, h7, h2⟩
  have h20 : NC D E B := by
    have hf : (CO D E B) → False := by
      intro h13
      have h14 : CO E D B := («lemma:collinearorder» D E B h13).1
      have h15 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
      have h16 : CO E D A := («lemma:collinearorder» A E D h15).2.1
      have h17 : NE E D := («lemma:betweennotequal» A E D h2).1
      have h18 : CO D B A := «lemma:collinear4» E D B A h14 h16 h17
      have h19 : CO A D B := («lemma:collinearorder» D B A h18).2.2.1
      exact nc_co_false h6 h19
    exact nc_of_not_co hf
  have h21 : CO E F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h22 : CO D E F := («lemma:collinearorder» E F D h21).2.2.1
  have h23 : E = E := «cn:equalityreflexive» E
  have h24 : CO D E E := Or.inr (Or.inr (Or.inl h23))
  have h25 : NE E F := («lemma:betweennotequal» A E F h7).1
  have h26 : NE F E := «lemma:inequalitysymmetric» E F h25
  have h27 : NC F E B := «lemma:NChelper» D E B F E h20 h22 h24 h26
  have h28 : NC E B F := («lemma:NCorder» F E B h27).2.1
  have h29 : TR E B F := h28
  have h30 : TG B E E F B F := «proposition:20» E B F h29
  have h31 : NE A E := («lemma:betweennotequal» A E F h7).2.1
  have h32 : NE B E := («lemma:NCdistinct» E B F h28).2.2.2.1
  have h33 : NE E D := («lemma:NCdistinct» D E B h20).2.2.2.1
  have h34 : EE E A E D := «lemma:oncircle» J E E D A h1 h33 h4
  have h35 : EE E B E D := «lemma:oncircle» J E E D B h1 h33 h5
  have h36 : EE E D E B := «lemma:congruencesymmetric» E B E D h35
  have h37 : EE E A E B := «lemma:congruencetransitive» E A E D E B h34 h36
  have h38 : EE A E B E := («lemma:congruenceflip» E A E B h37).1
  have h39 : EE E F E F := «cn:congruencereflexive» E F
  have h40 : EE B F B F := «cn:congruencereflexive» B F
  have h41 : LT B F A F := («lemma:together» B E E F B F A E F B F h30 h38 h39 h7 h40).1
  have h42 : EE B F F B := («lemma:congruenceflip» B F B F h40).2.2
  have h43 : LT F B A F := «lemma:lessthancongruence2» B F A F F B h41 h42
  have h44 : EE A F A F := «cn:congruencereflexive» A F
  have h45 : EE A F F A := («lemma:congruenceflip» A F A F h44).2.2
  have h46 : LT F B F A := «lemma:lessthancongruence» F B A F F A h43 h45
  have h47 : EE E F E F := «cn:congruencereflexive» E F
  have h48 : NC E F B := («lemma:NCorder» F E B h27).1
  have h49 : TR E F B := h48
  have h50 : EE E F E F := «cn:congruencereflexive» E F
  have h51 : BE E F D := h3
  have h52 : BE A E D := h2
  have h53 : BE A F D := «lemma:3.7a» A E F D h7 h51
  have h54 : TR F E B := h27
  have h55 : TG E F F B E B := «proposition:20» F E B h54
  have h56 : EE E B E D := «lemma:oncircle» J E E D B h1 h33 h5
  have h57 : LT F D F B := «lemma:togethersubtract» E F B D h55 h56 h51
  have h58 : LT F B F A := h46
  have h59 : LT F D F A := «lemma:lessthantransitive» F D F B F A h57 h58
  have h60 : (LT F B F A) ∧ (LT F D F B) ∧ (LT F D F A) := ⟨h46, h57, h59⟩
  exact h60

end Euclid
