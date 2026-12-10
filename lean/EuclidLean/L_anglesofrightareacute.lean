import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_supplementofright
import EuclidLean.Prop13
import EuclidLean.Prop17

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesofrightareacute» (A B C : 𝕄) (h1 : RR A B C) :
    (AC B A C) ∧ (AC B C A) ∧ (AC C A B) ∧ (AC A C B) := by
  have h2 : NC A B C := «lemma:rightangleNC» A B C h1
  have h3 : TR A B C := h2
  have h4 : NE A B := («lemma:NCdistinct» A B C h2).1
  have h5 : NE B C := («lemma:NCdistinct» A B C h2).2.1
  have h6 : NE B A := («lemma:NCdistinct» A B C h2).2.2.2.1
  have h7 : NE C B := («lemma:NCdistinct» A B C h2).2.2.2.2.1
  obtain ⟨P, Q, R, h8⟩ := «proposition:17» A B C h3
  obtain ⟨U, h9⟩ := «lemma:extension» A B A B h4 h4
  have h10 : BE A B U := h9.1
  have h11 : BE U B A := «axiom:betweennesssymmetry» A B U h10
  have h12 : NC C B A := («lemma:NCorder» A B C h2).2.2.2.2
  have h13 : RT A B C C B U := «proposition:13» U B A C h11 h12
  have h14 : AO B C A C B U := «lemma:fivehelper» A B C B C A P Q R C B U h8 h13
  have h15 : C = C := «cn:equalityreflexive» C
  have h16 : (BE B C C) ∨ (C = C) ∨ (BE B C C) := Or.inr (Or.inl h15)
  have h17 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h15)) h5
  have h18 : SU A B C C U := ⟨h17, h10⟩
  have h19 : (RR U B C) ∧ (RR C B U) := «lemma:supplementofright» A B C C U h18 h1
  have h20 : RR C B U := h19.2
  have h21 : AC B C A := ⟨C, B, U, h20, h14⟩
  have h22 : NC A C B := («lemma:NCorder» C B A h12).2.2.1
  have h23 : EA A C B B C A := «lemma:ABCequalsCBA» A C B h22
  have h24 : AO A C B C B U := «lemma:angleorderrespectscongruence2» B C A C B U A C B h14 h23
  have h25 : AC A C B := ⟨C, B, U, h20, h24⟩
  have h26 : RR C B A := «lemma:8.2» A B C h1
  have h27 : NC C B A := h12
  have h28 : TR C B A := h27
  obtain ⟨G, H, J, h29⟩ := «proposition:17» C B A h28
  obtain ⟨V, h30⟩ := «lemma:extension» C B C B h7 h7
  have h31 : BE C B V := h30.1
  have h32 : BE V B C := «axiom:betweennesssymmetry» C B V h31
  have h33 : RT C B A A B V := «proposition:13» V B C A h32 h2
  have h34 : AO B A C A B V := «lemma:fivehelper» C B A B A C G H J A B V h29 h33
  have h35 : A = A := «cn:equalityreflexive» A
  have h36 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h35)
  have h37 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h35)) h6
  have h38 : SU C B A A V := ⟨h37, h31⟩
  have h39 : (RR V B A) ∧ (RR A B V) := «lemma:supplementofright» C B A A V h38 h26
  have h40 : RR A B V := h39.2
  have h41 : AC B A C := ⟨A, B, V, h40, h34⟩
  have h42 : NC C A B := («lemma:NCorder» A C B h22).1
  have h43 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h42
  have h44 : AO C A B A B V := «lemma:angleorderrespectscongruence2» B A C A B V C A B h34 h43
  have h45 : AC C A B := ⟨A, B, V, h40, h44⟩
  have h46 : (AC B A C) ∧ (AC B C A) ∧ (AC C A B) ∧ (AC A C B) := ⟨h41, h21, h45, h25⟩
  exact h46

end Euclid
