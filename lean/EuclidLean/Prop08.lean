import EuclidLean.Basic
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:08» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : EE B C E F) :
    (EA B A C E D F) ∧ (EA C B A F E D) ∧ (EA A C B D F E) := by
  have h6 : E = E := «cn:equalityreflexive» E
  have h7 : F = F := «cn:equalityreflexive» F
  have h8 : B = B := «cn:equalityreflexive» B
  have h9 : C = C := «cn:equalityreflexive» C
  have h10 : D = D := «cn:equalityreflexive» D
  have h11 : A = A := «cn:equalityreflexive» A
  have h12 : NC A B C := h1
  have h13 : NC D E F := h2
  have h16 : NE A B := by
    intro h14
    have h15 : CO A B C := Or.inl h14
    exact nc_co_false h12 h15
  have h17 : NE B A := «lemma:inequalitysymmetric» A B h16
  have h20 : NE B C := by
    intro h18
    have h19 : CO A B C := Or.inr (Or.inr (Or.inl h18))
    exact nc_co_false h12 h19
  have h21 : NE C B := «lemma:inequalitysymmetric» B C h20
  have h24 : NE D E := by
    intro h22
    have h23 : CO D E F := Or.inl h22
    exact nc_co_false h13 h23
  have h25 : NE E D := «lemma:inequalitysymmetric» D E h24
  have h28 : NE A C := by
    intro h26
    have h27 : CO A B C := Or.inr (Or.inl h26)
    exact nc_co_false h12 h27
  have h29 : NE C A := «lemma:inequalitysymmetric» A C h28
  have h32 : NE D F := by
    intro h30
    have h31 : CO D E F := Or.inr (Or.inl h30)
    exact nc_co_false h13 h31
  have h33 : NE F D := «lemma:inequalitysymmetric» D F h32
  have h36 : NE E F := by
    intro h34
    have h35 : CO D E F := Or.inr (Or.inr (Or.inl h34))
    exact nc_co_false h13 h35
  have h37 : NE F E := «lemma:inequalitysymmetric» E F h36
  have h38 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl h6)) h24
  have h39 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl h7)) h32
  have h40 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h8)) h16
  have h41 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl h9)) h28
  have h44 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h42
      have h43 : CO A B C := («lemma:collinearorder» B A C h42).1
      exact nc_co_false h12 h43
    exact nc_of_not_co hf
  have h45 : EA B A C E D F := ⟨B, C, E, F, h40, h41, h38, h39, h3, h4, h5, h44⟩
  have h46 : EE B C E F := h5
  have h47 : EE B A E D := («lemma:congruenceflip» A B D E h3).1
  have h48 : EE C A F D := («lemma:congruenceflip» A C D F h4).1
  have h49 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h7)) h36
  have h50 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h10)) h25
  have h51 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h9)) h20
  have h52 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h11)) h17
  have h55 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h53
      have h54 : CO A B C := («lemma:collinearorder» C B A h53).2.2.2.2
      exact nc_co_false h12 h54
    exact nc_of_not_co hf
  have h56 : EA C B A F E D := ⟨C, A, F, D, h51, h52, h49, h50, h46, h47, h48, h55⟩
  have h57 : EE C A F D := («lemma:congruenceflip» A C D F h4).1
  have h58 : EE C B F E := («lemma:congruenceflip» B C E F h46).1
  have h59 : EE A B D E := h3
  have h60 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl h10)) h33
  have h61 : RA F E E := «lemma:ray4» F E E (Or.inr (Or.inl h6)) h37
  have h62 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h11)) h29
  have h63 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h8)) h21
  have h66 : NC A C B := by
    have hf : (CO A C B) → False := by
      intro h64
      have h65 : CO A B C := («lemma:collinearorder» A C B h64).2.2.2.1
      exact nc_co_false h12 h65
    exact nc_of_not_co hf
  have h67 : EA A C B D F E := ⟨A, B, D, E, h62, h63, h60, h61, h57, h58, h59, h66⟩
  have h68 : (EA B A C E D F) ∧ (EA C B A F E D) ∧ (EA A C B D F E) := ⟨h45, h56, h67⟩
  exact h68

end Euclid
