import EuclidLean.Basic
import EuclidLean.L_3_6c
import EuclidLean.L_3_7a
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderNC
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oncircle
import EuclidLean.L_ray4
import EuclidLean.L_together
import EuclidLean.L_togethersubtract
import EuclidLean.Prop20
import EuclidLean.Prop24

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07A» (J E D A F B C : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE E F D) (h4 : ON A J) (h5 : ON B J) (h6 : ON C J) (h7 : AO D E C D E B) :
    (LT F D F C) ∧ (LT F C F B) ∧ (LT F B F A) ∧ (LT F D F A) := by
  have h8 : (NC D E C) ∧ (NC D E B) := «lemma:angleorderNC» D E C D E B h7
  have h9 : NC D E C := h8.1
  have h10 : NC D E B := h8.2
  have h11 : BE A E F := «lemma:3.6c» A E D F h2 h3
  have h12 : RA E D F := ⟨A, h11, h2⟩
  have h13 : NE D B := («lemma:NCdistinct» D E B h10).2.2.1
  have h14 : B = B := «cn:equalityreflexive» B
  have h15 : NE E B := («lemma:NCdistinct» D E B h10).2.1
  have h16 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h14)) h15
  have h17 : C = C := «cn:equalityreflexive» C
  have h18 : NE E C := («lemma:NCdistinct» D E C h9).2.1
  have h19 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h17)) h18
  have h20 : EA D E C D E C := «lemma:equalanglesreflexive» D E C h9
  have h21 : EA D E B D E B := «lemma:equalanglesreflexive» D E B h10
  have h22 : EA D E C F E C := «lemma:equalangleshelper» D E C D E C F C h20 h12 h19
  have h23 : RA E D F := ⟨A, h11, h2⟩
  have h24 : EA D E B F E B := «lemma:equalangleshelper» D E B D E B F B h21 h23 h16
  have h25 : EA F E B D E B := «lemma:equalanglessymmetric» D E B F E B h24
  have h26 : AO D E C F E B := «lemma:angleorderrespectscongruence» D E C D E B F E B h7 h25
  have h27 : EA F E C D E C := «lemma:equalanglessymmetric» D E C F E C h22
  have h28 : AO F E C F E B := «lemma:angleorderrespectscongruence2» D E C F E B F E C h26 h27
  have h29 : NC D E B := h8.2
  have h30 : CO E F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h31 : CO D E F := («lemma:collinearorder» E F D h30).2.2.1
  have h32 : E = E := «cn:equalityreflexive» E
  have h33 : CO D E E := Or.inr (Or.inr (Or.inl h32))
  have h34 : NE E F := («lemma:betweennotequal» A E F h11).1
  have h35 : NE F E := «lemma:inequalitysymmetric» E F h34
  have h36 : NC F E B := «lemma:NChelper» D E B F E h29 h31 h33 h35
  have h37 : NC E B F := («lemma:NCorder» F E B h36).2.1
  have h38 : TR E B F := h37
  have h39 : TG B E E F B F := «proposition:20» E B F h38
  have h40 : NE A E := («lemma:betweennotequal» A E F h11).2.1
  have h41 : NE B E := («lemma:NCdistinct» E B F h37).2.2.2.1
  have h42 : NE E D := («lemma:NCdistinct» D E B h29).2.2.2.1
  have h43 : EE E A E D := «lemma:oncircle» J E E D A h1 h42 h4
  have h44 : EE E B E D := «lemma:oncircle» J E E D B h1 h42 h5
  have h45 : EE E D E B := «lemma:congruencesymmetric» E B E D h44
  have h46 : EE E A E B := «lemma:congruencetransitive» E A E D E B h43 h45
  have h47 : EE A E B E := («lemma:congruenceflip» E A E B h46).1
  have h48 : EE E F E F := «cn:congruencereflexive» E F
  have h49 : EE B F B F := «cn:congruencereflexive» B F
  have h50 : LT B F A F := («lemma:together» B E E F B F A E F B F h39 h47 h48 h11 h49).1
  have h51 : EE B F F B := («lemma:congruenceflip» B F B F h49).2.2
  have h52 : LT F B A F := «lemma:lessthancongruence2» B F A F F B h50 h51
  have h53 : EE A F A F := «cn:congruencereflexive» A F
  have h54 : EE A F F A := («lemma:congruenceflip» A F A F h53).2.2
  have h55 : LT F B F A := «lemma:lessthancongruence» F B A F F A h52 h54
  have h56 : EE E F E F := «cn:congruencereflexive» E F
  have h57 : EE E C E D := «lemma:oncircle» J E E D C h1 h42 h6
  have h58 : EE E D E C := «lemma:congruencesymmetric» E C E D h57
  have h59 : EE E B E C := «lemma:congruencetransitive» E B E D E C h44 h58
  have h60 : NC D E C := h8.1
  have h61 : NC F E C := «lemma:NChelper» D E C F E h60 h31 h33 h35
  have h62 : NC E F B := («lemma:NCorder» F E B h36).1
  have h63 : TR E F B := h62
  have h65 : NC E F C := («lemma:NCorder» F E C h61).1
  have h66 : TR E F C := h65
  have h67 : EE E F E F := «cn:congruencereflexive» E F
  have h68 : EE E B E C := h59
  have h69 : AO F E C F E B := h28
  have h70 : LT F C F B := «proposition:24» E F B E F C h63 h66 h67 h68 h69
  have h71 : TR F E C := h61
  have h72 : TG E F F C E C := «proposition:20» F E C h71
  have h73 : EE E C E D := «lemma:oncircle» J E E D C h1 h42 h6
  have h74 : LT F D F C := «lemma:togethersubtract» E F C D h72 h73 h3
  have h75 : BE E F D := h3
  have h76 : BE A E D := h2
  have h77 : BE A F D := «lemma:3.7a» A E F D h11 h75
  have h78 : LT F D F C := h74
  have h79 : LT F C F B := h70
  have h80 : LT F B F A := h55
  have h81 : LT F D F B := «lemma:lessthantransitive» F D F C F B h78 h79
  have h82 : LT F D F A := «lemma:lessthantransitive» F D F B F A h81 h80
  have h83 : (LT F D F C) ∧ (LT F C F B) ∧ (LT F B F A) ∧ (LT F D F A) := ⟨h74, h70, h55, h82⟩
  exact h83

end Euclid
