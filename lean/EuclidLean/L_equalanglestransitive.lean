import EuclidLean.Basic
import EuclidLean.L_angledistinct
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray4
import EuclidLean.L_raystrict
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglestransitive» (A B C D E F P Q R : 𝕄) (h1 : EA A B C D E F) (h2 : EA D E F P Q R) :
    EA A B C P Q R := by
  have h3 : NE A B := («lemma:angledistinct» A B C D E F h1).1
  have h4 : NE D E := («lemma:angledistinct» D E F P Q R h2).1
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h3
  have h6 : NE E D := «lemma:inequalitysymmetric» D E h4
  have h7 : NE E F := («lemma:angledistinct» D E F P Q R h2).2.1
  have h8 : NE B C := («lemma:angledistinct» A B C D E F h1).2.1
  have h9 : NE P Q := («lemma:angledistinct» D E F P Q R h2).2.2.2.1
  have h10 : NE Q P := «lemma:inequalitysymmetric» P Q h9
  obtain ⟨U, h11⟩ := «lemma:layoff» E D B A h6 h5
  obtain ⟨V, h12⟩ := «lemma:layoff» E F B C h7 h8
  have h13 : RA E D U := h11.1
  have h14 : RA E F V := h12.1
  have h15 : NE E U := «lemma:raystrict» E D U h13
  have h16 : NE E V := «lemma:raystrict» E F V h14
  have h17 : EA P Q R D E F := «lemma:equalanglessymmetric» D E F P Q R h2
  have h18 : NE Q R := («lemma:angledistinct» P Q R D E F h17).2.1
  obtain ⟨u, h19⟩ := «lemma:layoff» Q P E U h10 h15
  obtain ⟨v, h20⟩ := «lemma:layoff» Q R E V h18 h16
  have h21 : EE E U B A := h11.2
  have h22 : EE E V B C := h12.2
  have h23 : RA Q P u := h19.1
  have h24 : RA Q R v := h20.1
  have h25 : EE Q u E U := h19.2
  have h26 : EE Q v E V := h20.2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h27'⟩ := id h1
  have h27 : NC A B C := h27'.2.2.2.2.2.2.2
  have h28 : EA A B C D E F := h1
  have h29 : RA E D U := h11.1
  have h30 : RA E F V := h12.1
  have h31 : EA A B C U E V := «lemma:equalangleshelper» A B C D E F U V h28 h29 h30
  have h32 : EE B A E U := «lemma:congruencesymmetric» E U B A h21
  have h33 : EE B C E V := «lemma:congruencesymmetric» E V B C h22
  have h34 : (EE A C U V) ∧ (EA B A C E U V) ∧ (EA B C A E V U) := «proposition:04» B A E U C V h32 h33 h31
  have h35 : EE A C U V := h34.1
  have h36 : EE E U Q u := «lemma:congruencesymmetric» Q u E U h25
  have h37 : EE E V Q v := «lemma:congruencesymmetric» Q v E V h26
  have h38 : EA D E F u Q v := «lemma:equalangleshelper» D E F P Q R u v h2 h23 h24
  have h39 : EA u Q v D E F := «lemma:equalanglessymmetric» D E F u Q v h38
  have h40 : EA u Q v U E V := «lemma:equalangleshelper» u Q v D E F U V h39 h29 h30
  have h41 : EA U E V u Q v := «lemma:equalanglessymmetric» u Q v U E V h40
  have h42 : (EE U V u v) ∧ (EA E U V Q u v) ∧ (EA E V U Q v u) := «proposition:04» E U Q u V v h36 h37 h41
  have h43 : EE U V u v := h42.1
  have h44 : EE A C u v := «lemma:congruencetransitive» A C U V u v h35 h43
  have h45 : EE B A Q u := «lemma:congruencetransitive» B A E U Q u h32 h36
  have h46 : EE B C Q v := «lemma:congruencetransitive» B C E V Q v h33 h37
  have h47 : A = A := «cn:equalityreflexive» A
  have h48 : C = C := «cn:equalityreflexive» C
  have h49 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h47)) h5
  have h50 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h48)) h8
  have h51 : EA A B C P Q R := ⟨A, C, u, v, h49, h50, h23, h24, h45, h46, h44, h27⟩
  exact h51

end Euclid
