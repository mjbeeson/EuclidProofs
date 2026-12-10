import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop29

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:29B» (A G H D : 𝕄) (h1 : PR A G H D) (h2 : OS A G H D) :
    EA A G H G H D := by
  obtain ⟨a, g, h, d, m, h3⟩ := id h1
  have h4 : NE A G := h3.1
  have h5 : NE H D := h3.2.1
  have h6 : NE D H := «lemma:inequalitysymmetric» H D h5
  have h7 : CO A G a := h3.2.2.1
  have h8 : CO A G g := h3.2.2.2.1
  have h9 : NE a g := h3.2.2.2.2.1
  have h10 : NE h d := h3.2.2.2.2.2.2.2.1
  have h11 : BE a m d := h3.2.2.2.2.2.2.2.2.2.1
  have h12 : BE h m g := h3.2.2.2.2.2.2.2.2.2.2
  have h21 : NE H G := by
    intro h13
    have h14 : H = H := «cn:equalityreflexive» H
    have h15 : CO H D H := Or.inr (Or.inl h14)
    have h16 : G = G := «cn:equalityreflexive» G
    have h17 : CO A G G := Or.inr (Or.inr (Or.inl h16))
    have h18 : CO A G H := by subst h13; exact h17
    have h19 : ME A G H D := ⟨H, h4, h5, h18, h15⟩
    have h20 : ¬(ME A G H D) := h3.2.2.2.2.2.2.2.2.1
    exact h20 h19
  obtain ⟨B, h22⟩ := «lemma:extension» A G A G h4 h4
  obtain ⟨C, h23⟩ := «lemma:extension» D H D H h6 h6
  obtain ⟨E, h24⟩ := «lemma:extension» H G H G h21 h21
  have h25 : BE A G B := h22.1
  have h26 : BE D H C := h23.1
  have h27 : BE H G E := h24.1
  have h28 : NE A B := («lemma:betweennotequal» A G B h25).2.2
  have h29 : NE B A := «lemma:inequalitysymmetric» A B h28
  have h30 : NE D C := («lemma:betweennotequal» D H C h26).2.2
  have h31 : NE C D := «lemma:inequalitysymmetric» D C h30
  have h32 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25))))
  have h33 : CO G A B := («lemma:collinearorder» A G B h32).1
  have h34 : CO G A a := («lemma:collinearorder» A G a h7).1
  have h35 : NE G A := «lemma:inequalitysymmetric» A G h4
  have h36 : CO A B a := «lemma:collinear4» G A B a h33 h34 h35
  have h37 : CO G A g := («lemma:collinearorder» A G g h8).1
  have h38 : CO A B g := «lemma:collinear4» G A B g h33 h37 h35
  have h39 : CO D H C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))
  have h40 : CO H D C := («lemma:collinearorder» D H C h39).1
  have h41 : CO H D h := h3.2.2.2.2.2.1
  have h42 : CO D C h := «lemma:collinear4» H D C h h40 h41 h5
  have h43 : CO C D h := («lemma:collinearorder» D C h h42).1
  have h44 : CO H D d := h3.2.2.2.2.2.2.1
  have h45 : CO D d C := «lemma:collinear4» H D d C h44 h40 h5
  have h46 : CO C D d := («lemma:collinearorder» D d C h45).2.2.1
  have h47 : CO A B a := h36
  have h48 : CO A B g := h38
  have h49 : CO C D h := h43
  have h50 : CO C D d := h46
  have h64 : ¬(ME A B C D) := by
    intro h51
    obtain ⟨M, h52⟩ := id h51
    have h53 : CO A B M := h52.2.2.1
    have h54 : CO C D M := h52.2.2.2
    have h55 : CO B A G := («lemma:collinearorder» A G B h32).2.2.1
    have h56 : CO B A M := («lemma:collinearorder» A B M h53).1
    have h57 : CO A G M := «lemma:collinear4» B A G M h55 h56 h29
    have h58 : CO C D H := («lemma:collinearorder» D H C h39).2.2.1
    have h59 : CO D H M := «lemma:collinear4» C D H M h58 h54 h31
    have h60 : CO H D M := («lemma:collinearorder» D H M h59).1
    have h61 : (NE A G) ∧ (NE H D) ∧ (CO A G M) ∧ (CO H D M) := ⟨h4, h5, h57, h60⟩
    have h62 : ME A G H D := ⟨M, h4, h5, h57, h60⟩
    have h63 : ¬(ME A G H D) := h3.2.2.2.2.2.2.2.2.1
    exact h63 h62
  have h65 : PR A B C D := ⟨a, g, h, d, m, h28, h31, h47, h48, h9, h49, h50, h10, h64, h11, h12⟩
  have h66 : BE A G B := h22.1
  have h67 : BE C H D := «axiom:betweennesssymmetry» D H C h26
  have h68 : BE E G H := «axiom:betweennesssymmetry» H G E h27
  have h69 : (EA A G H G H D) ∧ (EA E G B G H D) ∧ (RT B G H G H D) := «proposition:29» A B C D G H E h65 h66 h67 h68 h2
  have h70 : EA A G H G H D := h69.1
  exact h70

end Euclid
