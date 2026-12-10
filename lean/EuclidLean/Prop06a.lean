import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.Prop03
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:06a» (A B C : 𝕄) (h1 : TR A B C) (h2 : EA A B C A C B) :
    ¬(LT A C A B) := by
  have h3 : NE A B := («lemma:angledistinct» A B C A C B h2).1
  have h4 : NE A C := («lemma:angledistinct» A B C A C B h2).2.2.1
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h3
  have h6 : NE C A := «lemma:inequalitysymmetric» A C h4
  have h7 : NE B C := («lemma:angledistinct» A B C A C B h2).2.1
  have h8 : NE C B := «lemma:inequalitysymmetric» B C h7
  have h58 : ¬(LT A C A B) := by
    intro h9
    have h10 : EE B A A B := «cn:equalityreverse» B A
    obtain ⟨D, h11⟩ := «proposition:03» A C A B B A h9 h10
    have h12 : BE B D A := h11.1
    have h13 : EE B D A C := h11.2
    have h14 : EE D B A C := («lemma:congruenceflip» B D A C h13).2.1
    have h15 : RA B A D := «lemma:ray4» B D A (Or.inl h12) h5
    have h16 : C = C := «cn:equalityreflexive» C
    have h17 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h16)) h7
    have h18 : NC A B C := h1
    have h19 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h18
    have h20 : EA A B C D B C := «lemma:equalangleshelper» A B C A B C D C h19 h15 h17
    have h21 : EA D B C A B C := «lemma:equalanglessymmetric» A B C D B C h20
    have h22 : EA D B C A C B := «lemma:equalanglestransitive» D B C A B C A C B h21 h2
    have h23 : EE B D C A := («lemma:congruenceflip» D B A C h14).1
    have h24 : EE B C C B := «cn:equalityreverse» B C
    have h25 : (EE D C A B) ∧ (EA B D C C A B) ∧ (EA B C D C B A) := «proposition:04» B D C A C B h23 h24 h22
    have h26 : EA B C D C B A := h25.2.2
    have h29 : NC C B A := by
      have hf : (CO C B A) → False := by
        intro h27
        have h28 : CO A B C := («lemma:collinearorder» C B A h27).2.2.2.2
        exact nc_co_false h18 h28
      exact nc_of_not_co hf
    have h30 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h29
    have h31 : EA B C D A B C := «lemma:equalanglestransitive» B C D C B A A B C h26 h30
    have h32 : EA A B C A C B := h2
    have h33 : EA B C D A C B := «lemma:equalanglestransitive» B C D A B C A C B h31 h32
    have h36 : NC A C B := by
      have hf : (CO A C B) → False := by
        intro h34
        have h35 : CO A B C := («lemma:collinearorder» A C B h34).2.2.2.1
        exact nc_co_false h18 h35
      exact nc_of_not_co hf
    have h37 : EA A C B B C A := «lemma:ABCequalsCBA» A C B h36
    have h38 : EA B C D B C A := «lemma:equalanglestransitive» B C D A C B B C A h33 h37
    have h39 : EA B C A B C D := «lemma:equalanglessymmetric» B C D B C A h38
    have h40 : B = B := «cn:equalityreflexive» B
    have h41 : A = A := «cn:equalityreflexive» A
    have h42 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h40)) h8
    have h43 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h41)) h6
    have h44 : BE B D A := h11.1
    have h53 : NC B C D := by
      have hf : (CO B C D) → False := by
        intro h45
        have h46 : CO B D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h44))))
        have h47 : CO D B A := («lemma:collinearorder» B D A h46).1
        have h48 : CO D B C := («lemma:collinearorder» B C D h45).2.2.1
        have h49 : NE B D := («lemma:betweennotequal» B D A h44).2.1
        have h50 : NE D B := «lemma:inequalitysymmetric» B D h49
        have h51 : CO B A C := «lemma:collinear4» D B A C h47 h48 h50
        have h52 : CO A B C := («lemma:collinearorder» B A C h51).1
        exact nc_co_false h18 h52
      exact nc_of_not_co hf
    have h54 : EA B C D B C D := «lemma:equalanglesreflexive» B C D h53
    have h55 : AO B C D B C A := ⟨B, D, A, h44, h42, h43, h54⟩
    have h56 : AO B C A B C A := «lemma:angleorderrespectscongruence2» B C D B C A B C A h55 h39
    have h57 : ¬(AO B C A B C A) := «lemma:angletrichotomy» B C A B C A h56
    exact h57 h56
  exact h58

end Euclid
