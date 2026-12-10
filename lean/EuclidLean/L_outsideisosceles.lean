import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.Prop05
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:outsideisosceles» (E B D P : 𝕄) (h1 : TR E B D) (h2 : EE E B E D) (h3 : BE P B D) :
    LT E D E P := by
  have h4 : BE D B P := «axiom:betweennesssymmetry» P B D h3
  have h5 : NC E B D := h1
  have h6 : NC E D B := («lemma:NCorder» E B D h5).2.2.2.1
  have h7 : NC D B E := («lemma:NCorder» E D B h6).2.1
  have h8 : B = B := «cn:equalityreflexive» B
  have h9 : CO D B B := Or.inr (Or.inr (Or.inl h8))
  have h10 : CO D B P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h11 : NE B P := («lemma:betweennotequal» D B P h4).1
  have h12 : NE P B := «lemma:inequalitysymmetric» B P h11
  have h13 : NC P B E := «lemma:NChelper» D B E P B h7 h10 h9 h12
  have h14 : NC E P B := («lemma:NCorder» P B E h13).2.2.1
  have h15 : TR E P B := h14
  have h16 : AO B P E E B D := («proposition:16» E P B D h15 h3).2
  have h17 : EA D B E E B D := «lemma:ABCequalsCBA» D B E h7
  have h18 : AO B P E D B E := «lemma:angleorderrespectscongruence» B P E E B D D B E h16 h17
  have h19 : NC E B D := («lemma:NCorder» E D B h6).2.2.2.1
  have h20 : TR E B D := h19
  have h21 : IS E B D := ⟨h20, h2⟩
  have h22 : EA E B D E D B := «proposition:05» E B D h21
  have h23 : EA E B D D B E := «lemma:ABCequalsCBA» E B D h19
  have h24 : EA D B E E D B := «lemma:equalanglestransitive» D B E E B D E D B h17 h22
  have h25 : EA E D B D B E := «lemma:equalanglessymmetric» D B E E D B h24
  have h26 : AO B P E E D B := «lemma:angleorderrespectscongruence» B P E D B E E D B h18 h25
  have h27 : NC B P E := («lemma:NCorder» P B E h13).1
  have h28 : EA B P E B P E := «lemma:equalanglesreflexive» B P E h27
  have h29 : BE P B D := «axiom:betweennesssymmetry» D B P h4
  have h30 : NE P B := («lemma:betweennotequal» P B D h29).2.1
  have h31 : RA P B D := «lemma:ray4» P D B (Or.inr (Or.inr (h29))) h30
  have h32 : E = E := «cn:equalityreflexive» E
  have h33 : NE P E := («lemma:NCdistinct» B P E h27).2.1
  have h34 : RA P E E := «lemma:ray4» P E E (Or.inr (Or.inl h32)) h33
  have h35 : EA B P E D P E := «lemma:equalangleshelper» B P E B P E D E h28 h31 h34
  have h36 : NC D B E := («lemma:NCorder» E D B h6).2.1
  have h37 : D = D := «cn:equalityreflexive» D
  have h38 : CO D B D := Or.inr (Or.inl h37)
  have h39 : CO D B P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h40 : NE D P := («lemma:betweennotequal» D B P h4).2.2
  have h41 : NC D P E := «lemma:NChelper» D B E D P h36 h38 h39 h40
  have h42 : EA D P E B P E := «lemma:equalanglessymmetric» B P E D P E h35
  have h43 : AO D P E E D B := «lemma:angleorderrespectscongruence2» B P E E D B D P E h26 h42
  have h44 : EA E D B E D B := «lemma:equalanglesreflexive» E D B h6
  have h45 : NE D E := («lemma:NCdistinct» D P E h41).2.2.1
  have h46 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl h32)) h45
  have h47 : NE D B := («lemma:betweennotequal» D B P h4).2.1
  have h48 : RA D B P := «lemma:ray4» D P B (Or.inr (Or.inr (h4))) h47
  have h49 : EA E D B E D P := «lemma:equalangleshelper» E D B E D B E P h44 h46 h48
  have h50 : EA E D P E D B := «lemma:equalanglessymmetric» E D B E D P h49
  have h51 : AO D P E E D P := «lemma:angleorderrespectscongruence» D P E E D B E D P h43 h50
  have h52 : NC E D P := («lemma:NCorder» D P E h41).2.2.1
  have h53 : TR E D P := h52
  have h54 : LT E D E P := «proposition:19» E D P h53 h51
  exact h54

end Euclid
