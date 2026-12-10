import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_angleorderNC
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16B» (J D P Q A B G F E : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A D B) (h5 : PA D G F A G) (h6 : PA E A A B A) (h7 : AO F A B E A B) :
    IC G J := by
  obtain ⟨X, h8⟩ := id h5
  have h9 : CO F A G := h8.2.1
  have h10 : CO F A X := h8.2.2.1
  have h11 : RR X G D := h8.2.2.2
  obtain ⟨Y, h12⟩ := id h6
  have h13 : CO A B Y := h12.2.2.1
  have h14 : RR Y A E := h12.2.2.2
  have h15 : NE A B := («lemma:betweennotequal» A D B h4).2.2
  have h16 : NE B A := «lemma:inequalitysymmetric» A B h15
  have h17 : NE A D := («lemma:betweennotequal» A D B h4).2.1
  have h18 : CO Y A B := («lemma:collinearorder» A B Y h13).2.2.1
  have h19 : RR B A E := «lemma:collinearright» Y A E B h14 h18 h16
  have h20 : RR E A B := «lemma:8.2» B A E h19
  have h21 : (BE A B D) ∨ (B = D) ∨ (BE A D B) := Or.inr (Or.inr (h4))
  have h22 : RA A D B := «lemma:ray4» A B D (Or.inr (Or.inr (h4))) h17
  have h23 : NC F A B := («lemma:angleorderNC» F A B E A B h7).1
  have h24 : NE F A := («lemma:NCdistinct» F A B h23).1
  have h34 : NE G A := by
    intro h25
    have h26 : A = G := «lemma:equalitysymmetric» G A h25
    have h27 : RR X A D := by subst h25; exact h11
    have h28 : CO X A F := («lemma:collinearorder» F A X h10).2.2.2.2
    have h29 : RR F A D := «lemma:collinearright» X A D F h27 h28 h24
    have h30 : RR F A B := «lemma:8.3» F A D B h29 h22
    have h31 : EA F A B E A B := «lemma:Euclid4» F A B E A B h30 h20
    have h32 : AO F A B F A B := «lemma:angleorderrespectscongruence» F A B E A B F A B h7 h31
    have h33 : ¬(AO F A B F A B) := «lemma:angletrichotomy» F A B F A B h32
    exact h33 h32
  have h35 : NE A G := «lemma:inequalitysymmetric» G A h34
  have h36 : CO A G X := «lemma:collinear4» F A G X h9 h10 h24
  have h37 : CO X G A := («lemma:collinearorder» A G X h36).2.2.2.2
  have h38 : RR A G D := «lemma:collinearright» X G D A h11 h37 h35
  have h39 : LT G D A D := («lemma:legsmallerhypotenuse» A G D h38).2
  have h40 : EE D A P Q := «axiom:circle-center-radius» J D P Q A h1 h2
  have h41 : EE A D P Q := («lemma:congruenceflip» D A P Q h40).2.1
  have h42 : LT G D P Q := «lemma:lessthancongruence» G D A D P Q h39 h41
  have h43 : EE G D D G := «cn:equalityreverse» G D
  have h44 : LT D G P Q := «lemma:lessthancongruence2» G D P Q D G h42 h43
  have h45 : (G = D) ∨ (LT D G P Q) := Or.inr (h44)
  have h46 : IC G J := ⟨D, P, Q, h1, Or.inr (h44)⟩
  exact h46

end Euclid
