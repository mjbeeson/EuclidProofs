import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_supplements
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.2» (A B C : 𝕄) (h1 : RR A B C) :
    RR C B A := by
  obtain ⟨D, h2⟩ := id h1
  have h3 : BE A B D := h2.1
  have h4 : EE A B D B := h2.2.1
  have h5 : NE B C := h2.2.2.2
  have h6 : NE C B := «lemma:inequalitysymmetric» B C h5
  obtain ⟨E, h7⟩ := «lemma:extension» C B B C h6 h5
  have h8 : BE C B E := h7.1
  have h9 : EE B E B C := h7.2
  have h10 : NE A B := («lemma:betweennotequal» A B D h3).2.1
  have h11 : NE B A := «lemma:inequalitysymmetric» A B h10
  have h12 : C = C := «cn:equalityreflexive» C
  have h13 : A = A := «cn:equalityreflexive» A
  have h14 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h12)) h5
  have h15 : NC A B C := «lemma:rightangleNC» A B C h1
  have h16 : SU A B C C D := ⟨h14, h3⟩
  have h17 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h13)) h11
  have h18 : SU C B A A E := ⟨h17, h8⟩
  have h19 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h15
  have h20 : EA C B D A B E := «lemma:supplements» A B C C B A C D A E h19 h16 h18
  have h21 : EE B C B E := «lemma:congruencesymmetric» B E B C h9
  have h22 : EE B D B A := («lemma:doublereverse» A B D B h4).1
  have h31 : NC E B A := by
    have hf : (CO E B A) → False := by
      intro h23
      have h24 : CO C B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h25 : CO E B C := («lemma:collinearorder» C B E h24).2.2.2.2
      have h26 : NE B E := («lemma:betweennotequal» C B E h8).1
      have h27 : NE E B := «lemma:inequalitysymmetric» B E h26
      have h28 : CO E B A := h23
      have h29 : CO B A C := «lemma:collinear4» E B A C h28 h25 h27
      have h30 : CO A B C := («lemma:collinearorder» B A C h29).1
      exact nc_co_false h15 h30
    exact nc_of_not_co hf
  have h34 : NC A B E := by
    have hf : (CO A B E) → False := by
      intro h32
      have h33 : CO E B A := («lemma:collinearorder» A B E h32).2.2.2.2
      exact nc_co_false h31 h33
    exact nc_of_not_co hf
  have h35 : EA A B E E B A := «lemma:ABCequalsCBA» A B E h34
  have h36 : EA C B D E B A := «lemma:equalanglestransitive» C B D A B E E B A h20 h35
  have h37 : (EE C D E A) ∧ (EA B C D B E A) ∧ (EA B D C B A E) := «proposition:04» B C B E D A h21 h22 h36
  have h38 : EE C D E A := h37.1
  have h39 : EE A C D C := h2.2.2.1
  have h40 : EE A C C D := («lemma:congruenceflip» A C D C h39).2.2
  have h41 : EE A C E A := «lemma:congruencetransitive» A C C D E A h40 h38
  have h42 : EE C A E A := («lemma:congruenceflip» A C E A h41).2.1
  have h43 : EE C B E B := («lemma:congruenceflip» B C B E h21).1
  have h44 : NE B A := «lemma:inequalitysymmetric» A B h10
  have h45 : (BE C B E) ∧ (EE C B E B) ∧ (EE C A E A) ∧ (NE B A) := ⟨h8, h43, h42, h11⟩
  have h46 : RR C B A := ⟨E, h8, h43, h42, h44⟩
  exact h46

end Euclid
