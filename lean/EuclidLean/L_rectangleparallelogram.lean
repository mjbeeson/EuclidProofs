import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_NCdistinct
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_rightangleNC

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectangleparallelogram» (A B C D : 𝕄) (h1 : RE A B C D) :
    PG A B C D := by
  have h2 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h3 : RR D A B := h2.1
  have h4 : RR A B C := h2.2.1
  have h5 : RR C D A := h2.2.2.2.1
  have h6 : CR A C B D := h2.2.2.2.2
  have h7 : NC D A B := «lemma:rightangleNC» D A B h3
  have h8 : NC A B C := «lemma:rightangleNC» A B C h4
  have h9 : NC C D A := «lemma:rightangleNC» C D A h5
  obtain ⟨M, h10⟩ := id h6
  have h11 : BE A M C := h10.1
  have h12 : BE B M D := h10.2
  have h36 : ¬(ME A B C D) := by
    intro h13
    obtain ⟨P, h14⟩ := id h13
    have h15 : CO A B P := h14.2.2.1
    have h16 : CO C D P := h14.2.2.2
    have h20 : NE A P := by
      intro h17
      have h18 : CO C D A := by subst h17; exact h16
      have h19 : NC C D A := h9
      exact nc_co_false h19 h18
    have h25 : NE D P := by
      intro h21
      have h22 : CO A B D := by subst h21; exact h15
      have h23 : CO D A B := («lemma:collinearorder» A B D h22).2.2.1
      have h24 : NC D A B := h7
      exact nc_co_false h24 h23
    have h26 : RR D A B := h2.1
    have h27 : RR C D A := h2.2.2.2.1
    have h28 : RR B A D := «lemma:8.2» D A B h26
    have h29 : CO B A P := («lemma:collinearorder» A B P h15).1
    have h30 : NE P A := «lemma:inequalitysymmetric» A P h20
    have h31 : RR P A D := «lemma:collinearright» B A D P h28 h29 h30
    have h32 : NE P D := «lemma:inequalitysymmetric» D P h25
    have h33 : RR P D A := «lemma:collinearright» C D A P h27 h16 h32
    have h34 : RR A D P := «lemma:8.2» P D A h33
    have h35 : ¬(RR P A D) := «lemma:8.7» A D P h34
    exact h35 h31
  have h37 : NE A B := («lemma:NCdistinct» A B C h8).1
  have h38 : NE C D := («lemma:NCdistinct» C D A h9).1
  have h39 : NE D C := («lemma:NCdistinct» C D A h9).2.2.2.1
  have h40 : A = A := «cn:equalityreflexive» A
  have h41 : CO A B A := Or.inr (Or.inl h40)
  have h42 : B = B := «cn:equalityreflexive» B
  have h43 : CO A B B := Or.inr (Or.inr (Or.inl h42))
  have h44 : C = C := «cn:equalityreflexive» C
  have h45 : CO C D C := Or.inr (Or.inl h44)
  have h46 : D = D := «cn:equalityreflexive» D
  have h47 : CO C D D := Or.inr (Or.inr (Or.inl h46))
  have h48 : BE A M C := h10.1
  have h49 : BE D M B := «axiom:betweennesssymmetry» B M D h12
  have h50 : (NE A B) ∧ (NE C D) ∧ (CO A B A) ∧ (CO A B B) ∧ (NE A B) ∧ (CO C D D) ∧ (CO C D C) ∧ (NE D C) ∧ (¬(ME A B C D)) ∧ (BE A M C) ∧ (BE D M B) := ⟨h37, h38, h41, h43, h37, h47, h45, h39, h36, h11, h49⟩
  have h51 : PR A B C D := ⟨A, B, D, C, M, h37, h38, h41, h43, h37, h47, h45, h39, h36, h48, h49⟩
  have h77 : ¬(ME A D B C) := by
    intro h52
    obtain ⟨P, h53⟩ := id h52
    have h54 : CO A D P := h53.2.2.1
    have h55 : CO B C P := h53.2.2.2
    have h60 : NE A P := by
      intro h56
      have h57 : CO B C A := by subst h56; exact h55
      have h58 : CO A B C := («lemma:collinearorder» B C A h57).2.2.1
      have h59 : NC A B C := h8
      exact nc_co_false h59 h58
    have h65 : NE B P := by
      intro h61
      have h62 : CO A D B := by subst h61; exact h54
      have h63 : CO D A B := («lemma:collinearorder» A D B h62).1
      have h64 : NC D A B := h7
      exact nc_co_false h64 h63
    have h66 : RR D A B := h2.1
    have h67 : RR A B C := h2.2.1
    have h68 : NE P A := «lemma:inequalitysymmetric» A P h60
    have h69 : CO D A P := («lemma:collinearorder» A D P h54).1
    have h70 : RR P A B := «lemma:collinearright» D A B P h66 h69 h68
    have h71 : RR C B A := «lemma:8.2» A B C h67
    have h72 : CO C B P := («lemma:collinearorder» B C P h55).1
    have h73 : NE P B := «lemma:inequalitysymmetric» B P h65
    have h74 : RR P B A := «lemma:collinearright» C B A P h71 h72 h73
    have h75 : RR B A P := «lemma:8.2» P A B h70
    have h76 : ¬(RR P B A) := «lemma:8.7» B A P h75
    exact h76 h74
  have h78 : NE A D := («lemma:NCdistinct» D A B h7).2.2.2.1
  have h79 : NE B C := («lemma:NCdistinct» A B C h8).2.1
  have h80 : D = D := «cn:equalityreflexive» D
  have h81 : CO A D A := Or.inr (Or.inl h40)
  have h82 : CO A D D := Or.inr (Or.inr (Or.inl h80))
  have h83 : CO B C B := Or.inr (Or.inl h42)
  have h84 : CO B C C := Or.inr (Or.inr (Or.inl h44))
  have h85 : NE A D := h78
  have h86 : NE B C := h79
  have h87 : ¬(ME A D B C) := h77
  have h88 : BE A M C := h10.1
  have h89 : PR A D B C := ⟨A, D, B, C, M, h85, h86, h81, h82, h85, h83, h84, h86, h87, h88, h12⟩
  have h90 : PG A B C D := ⟨h51, h89⟩
  exact h90

end Euclid
