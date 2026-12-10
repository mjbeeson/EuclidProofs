import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_congruenceflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareflip» (A B C D : 𝕄) (h1 : SQ A B C D) :
    SQ B A D C := by
  have h2 : (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) := h1
  have h3 : EE A B C D := h2.1
  have h4 : EE A B B C := h2.2.1
  have h5 : EE A B D A := h2.2.2.1
  have h6 : RR D A B := h2.2.2.2.1
  have h7 : RR A B C := h2.2.2.2.2.1
  have h8 : RR B C D := h2.2.2.2.2.2.1
  have h9 : RR C D A := h2.2.2.2.2.2.2
  have h10 : EE B A D C := («lemma:congruenceflip» A B C D h3).1
  have h11 : EE B A A D := («lemma:congruenceflip» A B D A h5).1
  have h12 : EE B A C B := («lemma:congruenceflip» A B B C h4).1
  have h13 : RR C B A := «lemma:8.2» A B C h7
  have h14 : RR B A D := «lemma:8.2» D A B h6
  have h15 : RR A D C := «lemma:8.2» C D A h9
  have h16 : RR D C B := «lemma:8.2» B C D h8
  have h17 : (EE B A D C) ∧ (EE B A A D) ∧ (EE B A C B) ∧ (RR C B A) ∧ (RR B A D) ∧ (RR A D C) ∧ (RR D C B) := ⟨h10, h11, h12, h13, h14, h15, h16⟩
  have h18 : SQ B A D C := ⟨h10, h11, h12, h13, h14, h15, h16⟩
  exact h18

end Euclid
