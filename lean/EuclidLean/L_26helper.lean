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
import EuclidLean.Prop04
import EuclidLean.Prop16

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:26helper» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : EA A B C D E F) (h3 : EA B C A E F D) (h4 : EE A B D E) :
    ¬(LT E F B C) := by
  have h5 : NC A B C := h1
  have h6 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h5
  have h7 : NE A B := («lemma:angledistinct» A B C A B C h6).1
  have h8 : NE B A := «lemma:inequalitysymmetric» A B h7
  have h9 : NE B C := («lemma:angledistinct» B C A E F D h3).1
  have h10 : NE C B := «lemma:inequalitysymmetric» B C h9
  have h11 : NE A C := («lemma:angledistinct» A B C A B C h6).2.2.1
  have h12 : NE C A := «lemma:inequalitysymmetric» A C h11
  have h62 : ¬(LT E F B C) := by
    intro h13
    obtain ⟨H, h14⟩ := id h13
    have h15 : BE B H C := h14.1
    have h16 : EE B H E F := h14.2
    have h17 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h5
    have h18 : A = A := «cn:equalityreflexive» A
    have h19 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h18)) h8
    have h20 : RA B C H := «lemma:ray4» B H C (Or.inl h15) h9
    have h21 : EA A B C A B H := «lemma:equalangleshelper» A B C A B C A H h17 h19 h20
    have h22 : EA A B H A B C := «lemma:equalanglessymmetric» A B C A B H h21
    have h23 : EA A B H D E F := «lemma:equalanglestransitive» A B H A B C D E F h22 h2
    have h24 : EE B A E D := («lemma:congruenceflip» A B D E h4).1
    have h25 : (EE A H D F) ∧ (EA B A H E D F) ∧ (EA B H A E F D) := «proposition:04» B A E D H F h24 h16 h23
    have h26 : EA E F D B C A := «lemma:equalanglessymmetric» B C A E F D h3
    have h34 : NC A C H := by
      have hf : (CO A C H) → False := by
        intro h27
        have h28 : CO H C A := («lemma:collinearorder» A C H h27).2.2.2.2
        have h29 : CO B H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
        have h30 : CO H C B := («lemma:collinearorder» B H C h29).2.1
        have h31 : NE H C := («lemma:betweennotequal» B H C h15).1
        have h32 : CO C A B := «lemma:collinear4» H C A B h28 h30 h31
        have h33 : CO A B C := («lemma:collinearorder» C A B h32).2.1
        exact nc_co_false h5 h33
      exact nc_of_not_co hf
    have h35 : TR A C H := h34
    have h36 : BE C H B := «axiom:betweennesssymmetry» B H C h15
    have h37 : AO H C A A H B := («proposition:16» A C H B h35 h36).2
    have h38 : RA C B H := «lemma:ray4» C H B (Or.inl h36) h10
    have h39 : A = A := «cn:equalityreflexive» A
    have h40 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h39)) h12
    have h43 : NC B C A := by
      have hf : (CO B C A) → False := by
        intro h41
        have h42 : CO A B C := («lemma:collinearorder» B C A h41).2.2.1
        exact nc_co_false h5 h42
      exact nc_of_not_co hf
    have h44 : EA B C A B C A := «lemma:equalanglesreflexive» B C A h43
    have h45 : EA B C A H C A := «lemma:equalangleshelper» B C A B C A H A h44 h38 h40
    have h46 : AO B C A A H B := «lemma:angleorderrespectscongruence2» H C A A H B B C A h37 h45
    have h47 : AO E F D A H B := «lemma:angleorderrespectscongruence2» B C A A H B E F D h46 h26
    have h48 : EA B H A E F D := h25.2.2
    have h57 : NC A H B := by
      have hf : (CO A H B) → False := by
        intro h49
        have h50 : CO H B A := («lemma:collinearorder» A H B h49).2.1
        have h51 : CO B H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
        have h52 : CO H B C := («lemma:collinearorder» B H C h51).1
        have h53 : NE B H := («lemma:betweennotequal» B H C h15).2.1
        have h54 : NE H B := «lemma:inequalitysymmetric» B H h53
        have h55 : CO B A C := «lemma:collinear4» H B A C h50 h52 h54
        have h56 : CO A B C := («lemma:collinearorder» B A C h55).1
        exact nc_co_false h5 h56
      exact nc_of_not_co hf
    have h58 : EA A H B B H A := «lemma:ABCequalsCBA» A H B h57
    have h59 : EA A H B E F D := «lemma:equalanglestransitive» A H B B H A E F D h58 h48
    have h60 : AO A H B A H B := «lemma:angleorderrespectscongruence2» E F D A H B A H B h47 h59
    have h61 : ¬(AO A H B A H B) := «lemma:angletrichotomy» A H B A H B h60
    exact h61 h60
  exact h62

end Euclid
