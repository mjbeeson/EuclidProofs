import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_PGrectangle
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel2
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_differenceofparts
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop33B
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rectanglecut» (A B C D E : 𝕄) (h1 : RE A B C D) (h2 : BE A E B) :
    ∃ X, (BE D X C) ∧ (RE A E X D) ∧ (RE E B C X) ∧ (EE D X A E) := by
  have h3 : (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D) := h1
  have h4 : RR D A B := h3.1
  have h5 : RR A B C := h3.2.1
  have h6 : PG A B C D := «lemma:rectangleparallelogram» A B C D h1
  have h7 : (EE A D B C) ∧ (EE A B D C) ∧ (EA B A D D C B) ∧ (EA A D C C B A) ∧ (TC B A D D C B) := «proposition:34» A B C D h6
  have h8 : EE A B D C := h7.2.1
  have h9 : EE A E A E := «cn:congruencereflexive» A E
  have h10 : LT A E A B := ⟨E, h2, h9⟩
  have h11 : LT A E D C := «lemma:lessthancongruence» A E A B D C h10 h8
  obtain ⟨X, h12⟩ := id h11
  have h13 : BE D X C := h12.1
  have h14 : EE D X A E := h12.2
  have h15 : PR A B C D := h6.1
  have h16 : PR A D B C := h6.2
  have h17 : TP A D B C := «lemma:paralleldef2B» A D B C h16
  have h18 : (NE A D) ∧ (NE B C) ∧ (¬(ME A D B C)) ∧ (SS B C A D) := h17
  have h19 : SS B C A D := h18.2.2.2
  have h20 : SS C B A D := («lemma:samesidesymmetric» B C A D h19).1
  have h21 : A = A := «cn:equalityreflexive» A
  have h22 : CO A A D := Or.inl h21
  have h23 : NE A B := («lemma:betweennotequal» A E B h2).2.2
  have h24 : (BE A E B) ∨ (B = E) ∨ (BE A B E) := Or.inl h2
  have h25 : RA A B E := «lemma:ray4» A E B (Or.inl h2) h23
  have h26 : SS C E A D := «lemma:sameside2» C B A D A E h20 h22 h25
  have h27 : SS E C A D := («lemma:samesidesymmetric» C E A D h26).1
  have h28 : D = D := «cn:equalityreflexive» D
  have h29 : CO A D D := Or.inr (Or.inr (Or.inl h28))
  have h30 : NE D C := («lemma:betweennotequal» D X C h13).2.2
  have h31 : (BE D X C) ∨ (C = X) ∨ (BE D C X) := Or.inl h13
  have h32 : RA D C X := «lemma:ray4» D X C (Or.inl h13) h30
  have h33 : SS E X A D := «lemma:sameside2» E C A D D X h27 h29 h32
  have h34 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h2)))))
  have h35 : CO A B A := Or.inr (Or.inl h21)
  have h36 : B = B := «cn:equalityreflexive» B
  have h37 : CO A B B := Or.inr (Or.inr (Or.inl h36))
  have h38 : CO D X C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h39 : CO C D X := («lemma:collinearorder» D X C h38).2.2.1
  have h40 : CO C D D := Or.inr (Or.inr (Or.inl h28))
  have h41 : C = C := «cn:equalityreflexive» C
  have h42 : CO C D C := Or.inr (Or.inl h41)
  have h43 : NE D X := («lemma:betweennotequal» D X C h13).2.1
  have h44 : NE X D := «lemma:inequalitysymmetric» D X h43
  have h45 : NE X C := («lemma:betweennotequal» D X C h13).1
  have h46 : NE A E := («lemma:betweennotequal» A E B h2).2.1
  have h47 : NE E A := «lemma:inequalitysymmetric» A E h46
  have h48 : NE E B := («lemma:betweennotequal» A E B h2).1
  have h49 : PR A B X D := «lemma:collinearparallel2» A B C D X D h15 h39 h40 h44
  have h50 : PR X D A B := «lemma:parallelsymmetric» A B X D h49
  have h51 : PR X D E A := «lemma:collinearparallel2» X D A B E A h50 h34 h35 h47
  have h52 : PR E A X D := «lemma:parallelsymmetric» X D E A h51
  have h53 : EE A E D X := «lemma:congruencesymmetric» D X A E h14
  have h54 : EE E A X D := («lemma:congruenceflip» A E D X h53).1
  have h55 : (PR E X A D) ∧ (EE E X A D) := «proposition:33B» E A X D h52 h54 h33
  have h56 : PR E X A D := h55.1
  have h57 : PR X D A E := «lemma:collinearparallel2» X D A B A E h50 h35 h34 h46
  have h58 : PR A E X D := «lemma:parallelsymmetric» X D A E h57
  have h59 : PR A D E X := «lemma:parallelsymmetric» E X A D h56
  have h60 : PG A E X D := ⟨h58, h59⟩
  have h61 : RR D A E := «lemma:8.3» D A B E h4 h25
  have h62 : RE A E X D := «lemma:PGrectangle» A E X D h60 h61
  have h63 : PR A B X C := «lemma:collinearparallel2» A B C D X C h15 h39 h42 h45
  have h64 : PR X C A B := «lemma:parallelsymmetric» A B X C h63
  have h65 : PR X C E B := «lemma:collinearparallel2» X C A B E B h64 h34 h37 h48
  have h66 : PR E B X C := «lemma:parallelsymmetric» X C E B h65
  have h67 : EE E B X C := «lemma:differenceofparts» A E D X B C h53 h8 h2 h13
  have h68 : PR B C A D := «lemma:parallelsymmetric» A D B C h16
  have h69 : TP B C A D := «lemma:paralleldef2B» B C A D h68
  have h70 : (NE B C) ∧ (NE A D) ∧ (¬(ME B C A D)) ∧ (SS A D B C) := h69
  have h71 : SS A D B C := h70.2.2.2
  have h72 : SS D A B C := («lemma:samesidesymmetric» A D B C h71).1
  have h73 : CO B B C := Or.inl h36
  have h74 : BE B E A := «axiom:betweennesssymmetry» A E B h2
  have h75 : NE B A := «lemma:inequalitysymmetric» A B h23
  have h76 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := Or.inl h74
  have h77 : RA B A E := «lemma:ray4» B E A (Or.inl h74) h75
  have h78 : SS D E B C := «lemma:sameside2» D A B C B E h72 h73 h77
  have h79 : SS E D B C := («lemma:samesidesymmetric» D E B C h78).1
  have h80 : CO B C C := Or.inr (Or.inr (Or.inl h41))
  have h81 : BE C X D := «axiom:betweennesssymmetry» D X C h13
  have h82 : NE C D := «lemma:inequalitysymmetric» D C h30
  have h83 : (BE C X D) ∨ (D = X) ∨ (BE C D X) := Or.inl h81
  have h84 : RA C D X := «lemma:ray4» C X D (Or.inl h81) h82
  have h85 : SS E X B C := «lemma:sameside2» E D B C C X h79 h80 h84
  have h86 : (PR E X B C) ∧ (EE E X B C) := «proposition:33B» E B X C h66 h67 h85
  have h87 : PR E X B C := h86.1
  have h88 : PR E B C X := («lemma:parallelflip» E B X C h66).2.1
  have h89 : PG E B C X := ⟨h88, h87⟩
  have h90 : (RR D A E) ∧ (RR A E X) ∧ (RR E X D) ∧ (RR X D A) ∧ (CR A X E D) := h62
  have h91 : RR A E X := h90.2.1
  have h92 : NE B E := «lemma:inequalitysymmetric» E B h48
  have h93 : CO A E B := («lemma:collinearorder» A B E h34).2.2.2.1
  have h94 : RR B E X := «lemma:collinearright» A E X B h91 h93 h92
  have h95 : RR X E B := «lemma:8.2» B E X h94
  have h96 : RE E B C X := «lemma:PGrectangle» E B C X h89 h95
  have h97 : (BE D X C) ∧ (RE A E X D) ∧ (RE E B C X) ∧ (EE D X A E) := ⟨h13, h62, h96, h14⟩
  exact ⟨X, h97⟩

end Euclid
