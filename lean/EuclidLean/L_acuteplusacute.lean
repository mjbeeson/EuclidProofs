import EuclidLean.Basic
import EuclidLean.L_3_6c
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_acuteplusright
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderNC
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_crossbar2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.Prop23C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:acuteplusacute» (A B C D E F : 𝕄) (h1 : AC A B C) (h2 : AC D E F) :
    ∃ X Y Z, AS A B C D E F X Y Z := by
  obtain ⟨G, H, J, h3⟩ := id h2
  have h4 : RR G H J := h3.1
  have h5 : AO D E F G H J := h3.2
  have h6 : (NC D E F) ∧ (NC G H J) := «lemma:angleorderNC» D E F G H J h5
  have h7 : NC D E F := h6.1
  obtain ⟨X, Y, R, h8⟩ := «lemma:acuteplusright» A B C G H J h1 h4
  obtain ⟨K, h9⟩ := id h8
  have h10 : EA A B C X Y K := h9.1
  have h11 : EA G H J K Y R := h9.2.1
  have h12 : BE X K R := h9.2.2
  have h13 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE X Y) ∧ (NE Y K) ∧ (NE X K) := «lemma:angledistinct» A B C X Y K h10
  have h14 : NE Y K := h13.2.2.2.2.1
  have h15 : EA K Y R G H J := «lemma:equalanglessymmetric» G H J K Y R h11
  have h16 : NC K Y R := «lemma:equalanglesNC» G H J K Y R h11
  have h17 : NC Y K R := («lemma:NCorder» K Y R h16).1
  have h18 : NE Y R := («lemma:NCdistinct» K Y R h16).2.1
  obtain ⟨W, V, h19⟩ := «proposition:23C» Y K D E F R h14 h7 h17
  have h20 : RA Y K V := h19.1
  have h21 : EA W Y V D E F := h19.2.1
  have h22 : SS W R Y K := h19.2.2
  have h23 : (NE W Y) ∧ (NE Y V) ∧ (NE W V) ∧ (NE D E) ∧ (NE E F) ∧ (NE D F) := «lemma:angledistinct» W Y V D E F h21
  have h24 : NE W Y := h23.1
  have h25 : NE Y W := «lemma:inequalitysymmetric» W Y h24
  have h26 : W = W := «cn:equalityreflexive» W
  have h27 : (BE Y W W) ∨ (W = W) ∨ (BE Y W W) := Or.inr (Or.inl h26)
  have h28 : RA Y W W := «lemma:ray4» Y W W (Or.inr (Or.inl h26)) h25
  have h29 : RA Y V K := «lemma:ray5» Y K V h20
  have h30 : EA D E F W Y V := «lemma:equalanglessymmetric» W Y V D E F h21
  have h31 : EA D E F W Y K := «lemma:equalangleshelper» D E F W Y V W K h30 h28 h29
  have h32 : NC W Y K := «lemma:equalanglesNC» D E F W Y K h31
  have h33 : EA W Y K K Y W := «lemma:ABCequalsCBA» W Y K h32
  have h34 : EA D E F K Y W := «lemma:equalanglestransitive» D E F W Y K K Y W h31 h33
  have h35 : EA K Y W D E F := «lemma:equalanglessymmetric» D E F K Y W h34
  have h36 : AO D E F K Y R := «lemma:angleorderrespectscongruence» D E F G H J K Y R h5 h15
  have h37 : AO K Y W K Y R := «lemma:angleorderrespectscongruence2» D E F K Y R K Y W h36 h35
  have h38 : K = K := «cn:equalityreflexive» K
  have h39 : (BE Y K K) ∨ (K = K) ∨ (BE Y K K) := Or.inr (Or.inl h38)
  have h40 : RA Y K K := «lemma:ray4» Y K K (Or.inr (Or.inl h38)) h14
  have h41 : R = R := «cn:equalityreflexive» R
  have h42 : (BE Y R R) ∨ (R = R) ∨ (BE Y R R) := Or.inr (Or.inl h41)
  have h43 : RA Y R R := «lemma:ray4» Y R R (Or.inr (Or.inl h41)) h18
  obtain ⟨Z, h44⟩ := «lemma:crossbar2» K Y W R K R h37 h22 h40 h43
  have h45 : BE R Z K := h44.1
  have h46 : RA Y W Z := h44.2
  have h47 : BE K Z R := «axiom:betweennesssymmetry» R Z K h45
  have h48 : BE X K Z := «lemma:3.6c» X K R Z h12 h47
  have h49 : EA D E F K Y Z := «lemma:equalangleshelper» D E F K Y W K Z h34 h40 h46
  have h50 : AS A B C D E F X Y Z := ⟨K, h10, h49, h48⟩
  exact ⟨X, Y, Z, h50⟩

end Euclid
