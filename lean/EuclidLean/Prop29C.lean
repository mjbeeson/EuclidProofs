import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop29

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29C» (G B H D E : 𝕄) (h1 : PR G B H D) (h2 : SS B D G H) (h3 : BE E G H) :
    (EA E G B G H D) ∧ (RT B G H G H D) := by
  have h4 : NC G B H := («lemma:parallelNC» G B H D h1).1
  have h7 : NE G B := by
    intro h5
    have h6 : CO G B H := Or.inl h5
    exact nc_co_false h4 h6
  have h8 : NE B G := «lemma:inequalitysymmetric» G B h7
  obtain ⟨A, h9⟩ := «lemma:extension» B G B G h8 h8
  have h10 : BE B G A := h9.1
  have h11 : BE A G B := «axiom:betweennesssymmetry» B G A h10
  have h12 : NE A B := («lemma:betweennotequal» A G B h11).2.2
  have h13 : CO A B G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h11)))))
  have h14 : CO G B A := («lemma:collinearorder» A B G h13).2.2.2.2
  have h15 : PR H D G B := «lemma:parallelsymmetric» G B H D h1
  have h16 : PR H D A B := «lemma:collinearparallel» H D G B A h15 h14 h12
  have h17 : PR H D B A := («lemma:parallelflip» H D A B h16).2.1
  have h18 : CO B A G := («lemma:collinearorder» A B G h13).1
  have h19 : NE G A := («lemma:betweennotequal» B G A h10).1
  have h20 : PR H D G A := «lemma:collinearparallel» H D B A G h17 h18 h19
  have h21 : PR H D A G := («lemma:parallelflip» H D G A h20).2.1
  have h22 : PR A G H D := «lemma:parallelsymmetric» H D A G h21
  obtain ⟨a, g, h, d, m, h23⟩ := id h22
  have h24 : NE A G := h23.1
  have h25 : NE H D := h23.2.1
  have h26 : NE D H := «lemma:inequalitysymmetric» H D h25
  have h27 : CO A G a := h23.2.2.1
  have h28 : CO A G g := h23.2.2.2.1
  have h29 : NE a g := h23.2.2.2.2.1
  have h30 : NE h d := h23.2.2.2.2.2.2.2.1
  have h31 : BE a m d := h23.2.2.2.2.2.2.2.2.2.1
  have h32 : BE h m g := h23.2.2.2.2.2.2.2.2.2.2
  obtain ⟨C, h33⟩ := «lemma:extension» D H D H h26 h26
  have h34 : BE A G B := h11
  have h35 : BE D H C := h33.1
  have h36 : BE H G E := «axiom:betweennesssymmetry» E G H h3
  have h37 : NE A B := («lemma:betweennotequal» A G B h34).2.2
  have h38 : NE B A := «lemma:inequalitysymmetric» A B h37
  have h39 : NE D C := («lemma:betweennotequal» D H C h35).2.2
  have h40 : NE C D := «lemma:inequalitysymmetric» D C h39
  have h41 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34))))
  have h42 : CO G A B := («lemma:collinearorder» A G B h41).1
  have h43 : CO G A a := («lemma:collinearorder» A G a h27).1
  have h44 : NE G A := «lemma:inequalitysymmetric» A G h24
  have h45 : CO A B a := «lemma:collinear4» G A B a h42 h43 h44
  have h46 : CO G A g := («lemma:collinearorder» A G g h28).1
  have h47 : CO A B g := «lemma:collinear4» G A B g h42 h46 h44
  have h48 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
  have h49 : CO H D C := («lemma:collinearorder» D H C h48).1
  have h50 : CO H D h := h23.2.2.2.2.2.1
  have h51 : CO D C h := «lemma:collinear4» H D C h h49 h50 h25
  have h52 : CO C D h := («lemma:collinearorder» D C h h51).1
  have h53 : CO H D d := h23.2.2.2.2.2.2.1
  have h54 : CO D d C := «lemma:collinear4» H D d C h53 h49 h25
  have h55 : CO C D d := («lemma:collinearorder» D d C h54).2.2.1
  have h56 : CO A B a := h45
  have h57 : CO A B g := h47
  have h58 : CO C D h := h52
  have h59 : CO C D d := h55
  have h73 : ¬(ME A B C D) := by
    intro h60
    obtain ⟨M, h61⟩ := id h60
    have h62 : CO A B M := h61.2.2.1
    have h63 : CO C D M := h61.2.2.2
    have h64 : CO B A G := («lemma:collinearorder» A B G h13).1
    have h65 : CO B A M := («lemma:collinearorder» A B M h62).1
    have h66 : CO A G M := «lemma:collinear4» B A G M h64 h65 h38
    have h67 : CO C D H := («lemma:collinearorder» D H C h48).2.2.1
    have h68 : CO D H M := «lemma:collinear4» C D H M h67 h63 h40
    have h69 : CO H D M := («lemma:collinearorder» D H M h68).1
    have h70 : (NE A G) ∧ (NE H D) ∧ (CO A G M) ∧ (CO H D M) := ⟨h24, h25, h66, h69⟩
    have h71 : ME A G H D := ⟨M, h24, h25, h66, h69⟩
    have h72 : ¬(ME A G H D) := h23.2.2.2.2.2.2.2.2.1
    exact h72 h71
  have h74 : PR A B C D := ⟨a, g, h, d, m, h37, h40, h56, h57, h29, h58, h59, h30, h73, h31, h32⟩
  have h75 : BE A G B := h11
  have h76 : BE C H D := «axiom:betweennesssymmetry» D H C h35
  have h77 : BE E G H := «axiom:betweennesssymmetry» H G E h36
  have h78 : G = G := «cn:equalityreflexive» G
  have h79 : CO G H G := Or.inr (Or.inl h78)
  have h80 : NC G B H := («lemma:parallelNC» G B H D h1).1
  have h81 : NC G H B := («lemma:NCorder» G B H h80).2.2.2.1
  have h82 : SS D B G H := («lemma:samesidesymmetric» B D G H h2).1
  have h83 : OS B G H A := ⟨G, h10, h79, h81⟩
  have h84 : OS D G H A := «lemma:planeseparation» D B G H A h82 h83
  have h85 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h84
  have h86 : (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := «proposition:29» A B C D G H E h74 h75 h76 h77 h85
  have h87 : EA E G B G H D := h86.2.1
  have h88 : RT B G H G H D := h86.2.2
  have h89 : (EA E G B G H D) ∧ (RT B G H G H D) := ⟨h87, h88⟩
  exact h89

end Euclid
