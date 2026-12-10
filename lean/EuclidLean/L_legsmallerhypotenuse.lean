import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:legsmallerhypotenuse» (A B C : 𝕄) (h1 : RR A B C) :
    (LT A B A C) ∧ (LT B C A C) := by
  have h2 : RR C B A := «lemma:8.2» A B C h1
  obtain ⟨D, h3⟩ := id h2
  have h4 : BE C B D := h3.1
  have h5 : EE C B D B := h3.2.1
  have h6 : EE C A D A := h3.2.2.1
  have h7 : NE B A := h3.2.2.2
  have h8 : NC A B C := «lemma:rightangleNC» A B C h1
  have h9 : TR A B C := h8
  have h12 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h10
      have h11 : CO A B C := («lemma:collinearorder» A C B h10).2.2.2.1
      exact nc_co_false h8 h11
    exact nc_of_not_co hf
  have h13 : TR A C B := h12
  have h14 : (AO C A B A B D) ∧ (AO B C A A B D) := «proposition:16» A C B D h13 h4
  have h15 : AO C A B A B D := h14.1
  have h16 : A = A := «cn:equalityreflexive» A
  have h17 : C = C := «cn:equalityreflexive» C
  have h18 : D = D := «cn:equalityreflexive» D
  have h21 : NE B C := by
    intro h19
    have h20 : CO A B C := Or.inr (Or.inr (Or.inl h19))
    exact nc_co_false h8 h20
  have h22 : NE B D := («lemma:betweennotequal» C B D h4).1
  have h23 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h16)) h7
  have h24 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h17)) h21
  have h25 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h18)) h22
  have h26 : EE B A B A := «cn:congruencereflexive» B A
  have h27 : EE B D B C := («lemma:doublereverse» C B D B h5).1
  have h28 : EE A D A C := («lemma:doublereverse» C A D A h6).1
  have h38 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h29
      have h30 : CO C B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      have h31 : CO D B C := («lemma:collinearorder» C B D h30).2.2.2.2
      have h32 : CO D B A := («lemma:collinearorder» A B D h29).2.2.2.2
      have h33 : NE B D := («lemma:betweennotequal» C B D h4).1
      have h34 : NE D B := «lemma:inequalitysymmetric» B D h33
      have h35 : CO B C A := «lemma:collinear4» D B C A h31 h32 h34
      have h36 : CO A B C := («lemma:collinearorder» B C A h35).2.2.1
      have h37 : NC A B C := h8
      exact nc_co_false h37 h36
    exact nc_of_not_co hf
  have h39 : EA A B D A B C := ⟨A, D, A, C, h23, h25, h23, h24, h26, h27, h28, h38⟩
  have h40 : EA A B C A B D := «lemma:equalanglessymmetric» A B D A B C h39
  have h41 : AO B C A A B D := h14.2
  have h42 : AO B C A A B C := «lemma:angleorderrespectscongruence» B C A A B D A B C h41 h40
  have h43 : TR A B C := h9
  have h44 : LT A B A C := «proposition:19» A B C h43 h42
  have h45 : AO C A B A B C := «lemma:angleorderrespectscongruence» C A B A B D A B C h15 h40
  have h49 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h46
      have h47 : CO A B C := («lemma:collinearorder» B A C h46).1
      have h48 : NC A B C := h8
      exact nc_co_false h48 h47
    exact nc_of_not_co hf
  have h50 : EA B A C C A B := «lemma:ABCequalsCBA» B A C h49
  have h51 : AO B A C A B C := «lemma:angleorderrespectscongruence2» C A B A B C B A C h45 h50
  have h54 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h52
      have h53 : CO A B C := («lemma:collinearorder» C B A h52).2.2.2.2
      exact nc_co_false h8 h53
    exact nc_of_not_co hf
  have h55 : TR C B A := h54
  have h56 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h54
  have h57 : AO B A C C B A := «lemma:angleorderrespectscongruence» B A C A B C C B A h51 h56
  have h58 : LT C B C A := «proposition:19» C B A h55 h57
  have h59 : EE C B B C := «cn:equalityreverse» C B
  have h60 : LT B C C A := «lemma:lessthancongruence2» C B C A B C h58 h59
  have h61 : EE C A A C := «cn:equalityreverse» C A
  have h62 : LT B C A C := «lemma:lessthancongruence» B C C A A C h60 h61
  have h63 : (LT A B A C) ∧ (LT B C A C) := ⟨h44, h62⟩
  exact h63

end Euclid
