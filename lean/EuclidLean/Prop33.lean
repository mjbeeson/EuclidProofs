import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglestransitive
import EuclidLean.Prop04
import EuclidLean.Prop27B
import EuclidLean.Prop29B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:33» (A B C D M : 𝕄) (h1 : PR A B C D) (h2 : EE A B C D) (h3 : BE A M D) (h4 : BE B M C) :
    (PR A C B D) ∧ (EE A C B D) := by
  obtain ⟨a, b, c, d, m, h5⟩ := id h1
  have h6 : ¬(ME A B C D) := h5.2.2.2.2.2.2.2.2.1
  have h7 : NE A B := h5.1
  have h8 : NE C D := h5.2.1
  have h9 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h10 : CO B C M := («lemma:collinearorder» B M C h9).2.2.2.1
  have h16 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h11
      have h12 : CO A B C := («lemma:collinearorder» B C A h11).2.2.1
      have h13 : C = C := «cn:equalityreflexive» C
      have h14 : CO C D C := Or.inr (Or.inl h13)
      have h15 : ME A B C D := ⟨C, h7, h8, h12, h14⟩
      exact h6 h15
    exact nc_of_not_co hf
  have h17 : OS A B C D := ⟨M, h3, h10, h16⟩
  have h18 : EA A B C B C D := «proposition:29B» A B C D h1 h17
  have h25 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h19
      have h20 : CO C D B := («lemma:collinearorder» B C D h19).2.1
      have h21 : B = B := «cn:equalityreflexive» B
      have h22 : CO A B B := Or.inr (Or.inr (Or.inl h21))
      have h23 : ME A B C D := ⟨B, h7, h8, h22, h20⟩
      have h24 : ¬(ME A B C D) := h5.2.2.2.2.2.2.2.2.1
      exact h24 h23
    exact nc_of_not_co hf
  have h26 : EA B C D D C B := «lemma:ABCequalsCBA» B C D h25
  have h27 : EA A B C D C B := «lemma:equalanglestransitive» A B C B C D D C B h18 h26
  have h28 : EE B C B C := «cn:congruencereflexive» B C
  have h29 : NC A B C := («lemma:NCorder» B C A h16).2.2.1
  have h30 : EE B A C D := («lemma:congruenceflip» A B C D h2).2.1
  have h31 : EE B C C B := («lemma:congruenceflip» B C B C h28).2.2
  have h32 : (EE A C D B) ∧ (EA B A C C D B) ∧ (EA B C A C B D) := «proposition:04» B A C D C B h30 h31 h27
  have h33 : EE A C D B := h32.1
  have h34 : EA B C A C B D := h32.2.2
  have h35 : NC A C B := («lemma:NCorder» A B C h29).2.2.2.1
  have h36 : EA A C B B C A := «lemma:ABCequalsCBA» A C B h35
  have h37 : EA A C B C B D := «lemma:equalanglestransitive» A C B B C A C B D h36 h34
  have h38 : EE A C B D := («lemma:congruenceflip» A C D B h33).2.2
  have h39 : BE A M D := h3
  have h40 : CO C B M := («lemma:collinearorder» B C M h10).1
  have h41 : NC C B A := («lemma:NCorder» B C A h16).1
  have h42 : (BE A M D) ∧ (CO C B M) ∧ (NC B C A) := ⟨h3, h40, h16⟩
  have h43 : OS A C B D := ⟨M, h39, h40, h41⟩
  have h44 : PR A C B D := «proposition:27B» A C B D h37 h43
  have h45 : (PR A C B D) ∧ (EE A C B D) := ⟨h44, h38⟩
  exact h45

end Euclid
