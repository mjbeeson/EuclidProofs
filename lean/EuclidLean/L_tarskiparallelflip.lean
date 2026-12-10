import EuclidLean.Basic
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:tarskiparallelflip» (A B C D : 𝕄) (h1 : TP A B C D) :
    (TP B A C D) ∧ (TP A B D C) ∧ (TP B A D C) := by
  have h2 : (NE A B) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (SS C D A B) := h1
  have h3 : NE A B := h2.1
  have h4 : NE C D := h2.2.1
  have h5 : ¬(ME A B C D) := h2.2.2.1
  have h6 : SS C D A B := h2.2.2.2
  have h7 : SS D C A B := («lemma:samesidesymmetric» C D A B h6).1
  have h8 : NE D C := «lemma:inequalitysymmetric» C D h4
  have h19 : ¬(ME A B D C) := by
    intro h9
    obtain ⟨T, h10⟩ := id h9
    have h11 : NE A B := h2.1
    have h12 : NE D C := h8
    have h13 : CO A B T := h10.2.2.1
    have h14 : CO D C T := h10.2.2.2
    have h15 : CO C D T := («lemma:collinearorder» D C T h14).1
    have h16 : NE C D := «lemma:inequalitysymmetric» D C h12
    have h17 : (NE A B) ∧ (NE C D) ∧ (CO A B T) ∧ (CO C D T) := ⟨h3, h4, h13, h15⟩
    have h18 : ME A B C D := ⟨T, h11, h16, h13, h15⟩
    exact h5 h18
  have h20 : (NE A B) ∧ (NE D C) ∧ (¬(ME A B D C)) ∧ (SS D C A B) := ⟨h3, h8, h19, h7⟩
  have h21 : TP A B D C := ⟨h3, h8, h19, h7⟩
  have h29 : ¬(ME B A C D) := by
    intro h22
    obtain ⟨T, h23⟩ := id h22
    have h24 : NE C D := h2.2.1
    have h25 : CO B A T := h23.2.2.1
    have h26 : CO C D T := h23.2.2.2
    have h27 : CO A B T := («lemma:collinearorder» B A T h25).1
    have h28 : ME A B C D := ⟨T, h3, h24, h27, h26⟩
    exact h5 h28
  have h30 : NE B A := «lemma:inequalitysymmetric» A B h3
  have h31 : SS C D B A := («lemma:samesidesymmetric» C D A B h6).2.1
  have h32 : SS D C B A := («lemma:samesidesymmetric» C D B A h31).1
  have h33 : (NE B A) ∧ (NE C D) ∧ (¬(ME B A C D)) ∧ (SS C D B A) := ⟨h30, h4, h29, h31⟩
  have h34 : TP B A C D := ⟨h30, h4, h29, h31⟩
  have h43 : ¬(ME B A D C) := by
    intro h35
    obtain ⟨T, h36⟩ := id h35
    have h37 : NE C D := h2.2.1
    have h38 : CO B A T := h36.2.2.1
    have h39 : CO D C T := h36.2.2.2
    have h40 : CO A B T := («lemma:collinearorder» B A T h38).1
    have h41 : CO C D T := («lemma:collinearorder» D C T h39).1
    have h42 : ME A B C D := ⟨T, h3, h37, h40, h41⟩
    exact h5 h42
  have h44 : (NE B A) ∧ (NE D C) ∧ (¬(ME B A D C)) ∧ (SS D C B A) := ⟨h30, h8, h43, h32⟩
  have h45 : TP B A D C := ⟨h30, h8, h43, h32⟩
  have h46 : (TP B A C D) ∧ (TP A B D C) ∧ (TP B A D C) := ⟨h34, h21, h45⟩
  exact h46

end Euclid
