import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_squareparallelogram
import EuclidLean.Prop04
import EuclidLean.Prop06

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.9» (A B C D : 𝕄) (h1 : SQ A B C D) :
    ∃ J M, (CI J M M A) ∧ (ON A J) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h3 : EE A B C D := h2.1
  have h4 : EE A B B C := h2.2.1
  have h5 : EE A B D A := h2.2.2.1
  have h6 : RR D A B := h2.2.2.2.1
  have h7 : RR A B C := h2.2.2.2.2.1
  have h8 : RR B C D := h2.2.2.2.2.2.1
  have h9 : RR C D A := h2.2.2.2.2.2.2
  have h10 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h11⟩ := «lemma:diagonalsbisect» A B C D h10
  have h12 : MI A M C := h11.1
  have h13 : MI B M D := h11.2
  have h14 : (BE A M C) ∧ (EE A M M C) := h12
  have h15 : BE A M C := h14.1
  have h16 : EE A M M C := h14.2
  have h17 : (BE B M D) ∧ (EE B M M D) := h13
  have h18 : BE B M D := h17.1
  have h19 : EE B M M D := h17.2
  have h20 : NC A B C := «lemma:rightangleNC» A B C h7
  have h21 : NC B C D := «lemma:rightangleNC» B C D h8
  have h22 : NC C D A := «lemma:rightangleNC» C D A h9
  have h23 : NC D A B := «lemma:rightangleNC» D A B h6
  have h24 : EE B A A B := «cn:equalityreverse» B A
  have h25 : EE B C A B := «lemma:congruencesymmetric» A B B C h4
  have h26 : EE B C D A := «lemma:congruencetransitive» B C A B D A h25 h5
  have h27 : EE B C A D := («lemma:congruenceflip» B C D A h26).2.2
  have h28 : RR B A D := «lemma:8.2» D A B h6
  have h29 : EA A B C B A D := «lemma:Euclid4» A B C B A D h7 h28
  have h30 : EE A C B D := («proposition:04» B A A B C D h24 h27 h29).1
  have h31 : EA B A C A B D := («proposition:04» B A A B C D h24 h27 h29).2.1
  have h32 : NC C A B := («lemma:NCorder» A B C h20).2.2.1
  have h33 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h32
  have h34 : EA C A B A B D := «lemma:equalanglestransitive» C A B B A C A B D h33 h31
  have h35 : NC A B D := («lemma:NCorder» D A B h23).2.1
  have h36 : EA A B D D B A := «lemma:ABCequalsCBA» A B D h35
  have h37 : EA C A B D B A := «lemma:equalanglestransitive» C A B A B D D B A h34 h36
  have h38 : NE A M := («lemma:betweennotequal» A M C h15).2.1
  have h39 : NE A C := («lemma:NCdistinct» A B C h20).2.2.1
  have h40 : (BE A M C) ∨ (M = C) ∨ (BE A C M) := Or.inl h15
  have h41 : RA A C M := «lemma:ray4» A M C (Or.inl h15) h39
  have h42 : NE A B := («lemma:NCdistinct» A B D h35).1
  have h43 : B = B := «cn:equalityreflexive» B
  have h44 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h43)
  have h45 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h43)) h42
  have h46 : EA C A B C A B := «lemma:equalanglesreflexive» C A B h32
  have h47 : EA C A B M A B := «lemma:equalangleshelper» C A B C A B M B h46 h41 h45
  have h48 : NE B M := («lemma:betweennotequal» B M D h18).2.1
  have h49 : NE B D := («lemma:NCdistinct» A B D h35).2.1
  have h50 : (BE B M D) ∨ (M = D) ∨ (BE B D M) := Or.inl h18
  have h51 : RA B D M := «lemma:ray4» B M D (Or.inl h18) h49
  have h52 : NE B A := «lemma:inequalitysymmetric» A B h42
  have h53 : A = A := «cn:equalityreflexive» A
  have h54 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h53)
  have h55 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h53)) h52
  have h56 : NC D B A := («lemma:NCorder» D A B h23).2.2.2.1
  have h57 : EA D B A D B A := «lemma:equalanglesreflexive» D B A h56
  have h58 : EA D B A M B A := «lemma:equalangleshelper» D B A D B A M A h57 h51 h55
  have h59 : EA M A B C A B := «lemma:equalanglessymmetric» C A B M A B h47
  have h60 : EA M A B D B A := «lemma:equalanglestransitive» M A B C A B D B A h59 h37
  have h61 : EA M A B M B A := «lemma:equalanglestransitive» M A B D B A M B A h60 h58
  have h62 : NC A C B := («lemma:NCorder» C A B h32).1
  have h63 : CO A C A := Or.inr (Or.inl h53)
  have h64 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h65 : CO A C M := («lemma:collinearorder» A M C h64).2.2.2.1
  have h66 : NC A M B := «lemma:NChelper» A C B A M h62 h63 h65 h38
  have h67 : NC M A B := («lemma:NCorder» A M B h66).1
  have h68 : TR M A B := h67
  have h69 : EE M A M B := «proposition:06» M A B h68 h61
  have h70 : EE A M B M := («lemma:congruenceflip» M A M B h69).1
  have h71 : EE M A M C := («lemma:congruenceflip» A M M C h16).2.1
  have h72 : EE M C M A := «lemma:congruencesymmetric» M A M C h71
  have h73 : EE M B M D := («lemma:congruenceflip» B M M D h19).2.1
  have h74 : EE M D M B := «lemma:congruencesymmetric» M B M D h73
  have h75 : EE M B M A := «lemma:congruencesymmetric» M A M B h69
  have h76 : EE M B M C := «lemma:congruencetransitive» M B M A M C h75 h71
  have h77 : EE B M C M := («lemma:congruenceflip» M B M C h76).1
  have h78 : EE M C M B := «lemma:congruencesymmetric» M B M C h76
  have h79 : EE M C M D := «lemma:congruencetransitive» M C M B M D h78 h73
  have h80 : EE C M D M := («lemma:congruenceflip» M C M D h79).1
  have h81 : EE M D M C := «lemma:congruencesymmetric» M C M D h79
  have h82 : EE M D M A := «lemma:congruencetransitive» M D M C M A h81 h72
  have h83 : NE M A := «lemma:inequalitysymmetric» A M h38
  obtain ⟨J, h84⟩ := «postulate:Euclid3» M A h83
  have h85 : EE M A M A := «cn:congruencereflexive» M A
  have h86 : ON A J := ⟨M, A, M, h84, h85, h83⟩
  have h87 : EE M B M A := «lemma:congruencesymmetric» M A M B h69
  have h88 : ON B J := ⟨M, A, M, h84, h87, h83⟩
  have h89 : ON C J := ⟨M, A, M, h84, h72, h83⟩
  have h90 : ON D J := ⟨M, A, M, h84, h82, h83⟩
  have h91 : (CI J M M A) ∧ (ON A J) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) := ⟨h84, h86, h88, h89, h90⟩
  exact ⟨J, M, h91⟩

end Euclid
