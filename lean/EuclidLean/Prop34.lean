import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCorder
import EuclidLean.L_angledistinct
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_ray4
import EuclidLean.Prop26A
import EuclidLean.Prop29B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:34» (A C D B : 𝕄) (h1 : PG A C D B) :
    (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) := by
  have h2 : (PR A C D B) ∧ (PR A B C D) := h1
  have h3 : PR A C D B := h2.1
  have h4 : PR A B C D := h2.2
  have h5 : PR A C B D := («lemma:parallelflip» A C D B h3).2.1
  obtain ⟨M, h6⟩ := «lemma:diagonalsmeet» A C D B h1
  have h7 : BE A M D := h6.1
  have h8 : BE C M B := h6.2
  have h9 : BE B M C := «axiom:betweennesssymmetry» C M B h8
  have h10 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h11 : CO B C M := («lemma:collinearorder» B M C h10).2.2.2.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h12'⟩ := id h4
  have h12 : ¬(ME A B C D) := h12'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h13'⟩ := id h4
  have h13 : NE A B := h13'.1
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h14'⟩ := id h4
  have h14 : NE C D := h14'.2.1
  have h21 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h15
      have h16 : CO A B C := («lemma:collinearorder» B C A h15).2.2.1
      have h17 : C = C := «cn:equalityreflexive» C
      have h18 : CO C D C := Or.inr (Or.inl h17)
      have h19 : (NE A B) ∧ (NE C D) ∧ (CO A B C) ∧ (CO C D C) := ⟨h13, h14, h16, h18⟩
      have h20 : ME A B C D := ⟨C, h13, h14, h16, h18⟩
      exact h12 h20
    exact nc_of_not_co hf
  have h22 : (BE A M D) ∧ (CO B C M) ∧ (NC B C A) := ⟨h7, h11, h21⟩
  have h23 : OS A B C D := ⟨M, h7, h11, h21⟩
  have h24 : EA A B C B C D := «proposition:29B» A B C D h4 h23
  have h32 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h25
      have h26 : CO C D B := («lemma:collinearorder» B C D h25).2.1
      have h27 : B = B := «cn:equalityreflexive» B
      have h28 : CO A B B := Or.inr (Or.inr (Or.inl h27))
      have h29 : (NE A B) ∧ (NE C D) ∧ (CO A B B) ∧ (CO C D B) := ⟨h13, h14, h28, h26⟩
      have h30 : ME A B C D := ⟨B, h13, h14, h28, h26⟩
      obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h31'⟩ := id h4
      have h31 : ¬(ME A B C D) := h31'.2.2.2.2.2.2.2.2.1
      exact h31 h30
    exact nc_of_not_co hf
  have h33 : EA B C D D C B := «lemma:ABCequalsCBA» B C D h32
  have h34 : EA A B C D C B := «lemma:equalanglestransitive» A B C B C D D C B h24 h33
  have h35 : PR A C B D := h5
  have h36 : BE A M D := h6.1
  have h37 : CO C B M := («lemma:collinearorder» B C M h11).1
  have h38 : NC C B A := («lemma:NCorder» B C A h21).1
  have h39 : OS A C B D := ⟨M, h36, h37, h38⟩
  have h40 : EA A C B C B D := «proposition:29B» A C B D h35 h39
  have h41 : NC A B C := («lemma:NCorder» B C A h21).2.2.1
  have h42 : EA B C A A C B := «lemma:ABCequalsCBA» B C A h21
  have h43 : EA B C A C B D := «lemma:equalanglestransitive» B C A A C B C B D h42 h40
  have h44 : EA A B C D C B := h34
  have h45 : TR A B C := h41
  have h46 : NC D C B := «lemma:equalanglesNC» A B C D C B h44
  have h47 : TR D C B := h46
  have h48 : EE B C C B := «cn:equalityreverse» B C
  have h49 : (EE A B D C) ∧ (EE A C D B) ∧ (EA B A C C D B) := «proposition:26A» A B C D C B h45 h47 h44 h43 h48
  have h50 : EE A B D C := h49.1
  have h51 : EE A B C D := («lemma:congruenceflip» A B D C h50).2.2
  have h52 : EE A C D B := h49.2.1
  have h53 : EE A C B D := («lemma:congruenceflip» A C D B h52).2.2
  have h54 : EE C A B D := («lemma:congruenceflip» A C D B h52).1
  have h55 : EA B A C C D B := h49.2.2
  have h56 : EE C B B C := «cn:equalityreverse» C B
  have h57 : (EE C A B D) ∧ (EE A B D C) ∧ (EE C B B C) := ⟨h54, h50, h56⟩
  have h58 : NC C A B := («lemma:NCorder» B C A h21).2.1
  have h59 : TR C A B := h58
  have h60 : TC C A B B D C := ⟨h54, h50, h56, h59⟩
  have h61 : EA C A B B D C := «lemma:equalanglesflip» B A C C D B h55
  have h62 : EE A D D A := «cn:equalityreverse» A D
  have h63 : A = A := «cn:equalityreflexive» A
  have h64 : D = D := «cn:equalityreflexive» D
  have h65 : NE A C := («lemma:angledistinct» A C B C B D h40).1
  have h66 : NE C A := «lemma:inequalitysymmetric» A C h65
  have h67 : NE C D := («lemma:angledistinct» B C D D C B h33).2.1
  have h68 : NE B A := («lemma:angledistinct» B A C C D B h55).1
  have h69 : NE D B := («lemma:angledistinct» B A C C D B h55).2.2.2.2.1
  have h70 : NE B D := «lemma:inequalitysymmetric» D B h69
  have h71 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h63)) h66
  have h72 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h64)) h67
  have h73 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h63)) h68
  have h74 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h64)) h70
  have h75 : EE B A C D := («lemma:congruenceflip» A B D C h50).1
  have h76 : EE C A B D := («lemma:congruenceflip» A C D B h52).1
  have h77 : EE B D C A := «lemma:congruencesymmetric» C A B D h76
  have h83 : NC A B D := by
    have hf : (CO A B D) → False := by
      intro h78
      have h79 : D = D := «cn:equalityreflexive» D
      have h80 : CO C D D := Or.inr (Or.inr (Or.inl h79))
      have h81 : (NE A B) ∧ (NE C D) ∧ (CO A B D) ∧ (CO C D D) := ⟨h13, h14, h78, h80⟩
      have h82 : ME A B C D := ⟨D, h13, h67, h78, h80⟩
      exact h12 h82
    exact nc_of_not_co hf
  have h84 : EA A B D D C A := ⟨A, D, D, A, h73, h74, h72, h71, h75, h77, h62, h83⟩
  have h85 : (EE A B C D) ∧ (EE A C B D) ∧ (EA C A B B D C) ∧ (EA A B D D C A) ∧ (TC C A B B D C) := ⟨h51, h53, h61, h84, h60⟩
  exact h85

end Euclid
