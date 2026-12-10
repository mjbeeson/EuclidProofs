import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_ray4
import EuclidLean.Prop05
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insideisosceles» (E G C Q : 𝕄) (h1 : TR E G C) (h2 : EE E G E C) (h3 : BE G Q C) :
    LT E Q E C := by
  have h5 : NC E G C := h1
  have h6 : NC G C E := («lemma:NCorder» E G C h5).2.1
  have h7 : G = G := «cn:equalityreflexive» G
  have h8 : CO G C G := Or.inr (Or.inl h7)
  have h9 : CO G Q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h10 : CO G C Q := («lemma:collinearorder» G Q C h9).2.2.2.1
  have h11 : NE G Q := («lemma:betweennotequal» G Q C h3).2.1
  have h12 : NC G Q E := «lemma:NChelper» G C E G Q h6 h8 h10 h11
  have h13 : NC E G Q := («lemma:NCorder» G Q E h12).2.2.1
  have h14 : TR E G Q := h13
  have h16 : AO Q G E E Q C := («proposition:16» E G Q C h14 h3).2
  have h17 : NC E G C := h1
  have h18 : NC E G C := («lemma:NCorder» G C E h6).2.2.1
  have h19 : TR E G C := h18
  have h20 : IS E G C := ⟨h19, h2⟩
  have h21 : EA E G C E C G := «proposition:05» E G C h20
  have h22 : NC E C G := («lemma:NCorder» E G C h18).2.2.2.1
  have h23 : EA E C G E C G := «lemma:equalanglesreflexive» E C G h22
  have h24 : E = E := «cn:equalityreflexive» E
  have h25 : NE C E := («lemma:NCdistinct» G C E h6).2.1
  have h26 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl h24)) h25
  have h27 : BE C Q G := «axiom:betweennesssymmetry» G Q C h3
  have h28 : NE C G := («lemma:NCdistinct» E C G h22).2.1
  have h29 : RA C G Q := «lemma:ray4» C Q G (Or.inl h27) h28
  have h30 : EA E C G E C Q := «lemma:equalangleshelper» E C G E C G E Q h23 h26 h29
  have h31 : EA E G C E C Q := «lemma:equalanglestransitive» E G C E C G E C Q h21 h30
  have h32 : NC C G E := («lemma:NCorder» G C E h6).1
  have h33 : EA C G E E G C := «lemma:ABCequalsCBA» C G E h32
  have h34 : EA C G E E C Q := «lemma:equalanglestransitive» C G E E G C E C Q h33 h31
  have h35 : NC Q G E := («lemma:NCorder» G Q E h12).1
  have h36 : EA Q G E Q G E := «lemma:equalanglesreflexive» Q G E h35
  have h37 : NE G Q := («lemma:NCdistinct» G Q E h12).1
  have h38 : RA G Q C := «lemma:ray4» G C Q (Or.inr (Or.inr (h3))) h37
  have h39 : G = G := «cn:equalityreflexive» G
  have h40 : NE G E := («lemma:NCdistinct» Q G E h35).2.1
  have h41 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl h24)) h40
  have h42 : EA Q G E C G E := «lemma:equalangleshelper» Q G E Q G E C E h36 h38 h41
  have h43 : EA Q G E E C Q := «lemma:equalanglestransitive» Q G E C G E E C Q h42 h34
  have h44 : EA E C Q Q G E := «lemma:equalanglessymmetric» Q G E E C Q h43
  have h45 : AO E C Q E Q C := «lemma:angleorderrespectscongruence2» Q G E E Q C E C Q h16 h44
  have h46 : NC E C Q := «lemma:equalanglesNC» Q G E E C Q h43
  have h47 : EA E C Q Q C E := «lemma:ABCequalsCBA» E C Q h46
  have h48 : EA Q C E E C Q := «lemma:equalanglessymmetric» E C Q Q C E h47
  have h49 : NC E Q C := («lemma:NCorder» E C Q h46).2.2.2.1
  have h50 : TR E Q C := h49
  have h51 : AO Q C E E Q C := «lemma:angleorderrespectscongruence2» E C Q E Q C Q C E h45 h48
  have h52 : LT E Q E C := «proposition:19» E Q C h50 h51
  exact h52

end Euclid
