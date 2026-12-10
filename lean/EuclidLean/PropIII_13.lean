import EuclidLean.Basic
import EuclidLean.L_III_13A
import EuclidLean.L_III_13B
import EuclidLean.L_III_13C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.13» (J F P Q K G R S A B : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : NE F G) (h4 : CT J K A) (h5 : CT J K B) :
    A = B := by
  have h6 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := «lemma:III.13C» J F P Q K G R S A h1 h2 h3 h4
  have h37 : A = B := by
    rcases h6 with h8 | h15 | h28
    · obtain ⟨M, h9⟩ := id h8
      have h10 : ON M J := h9.2.1
      have h11 : IC M K := h9.2.2
      have h12 : TI J K B := ⟨M, h5, h10, h11⟩
      have h13 : A = B := «lemma:III.13B» J F P Q K G R S A B h1 h2 h8 h12
      exact h13
    · obtain ⟨M, h16⟩ := id h15
      have h17 : ON M K := h16.2.1
      have h18 : IC M J := h16.2.2
      have h19 : (ON B J) ∧ (ON B K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h5
      have h20 : ON B J := h19.1
      have h21 : ON B K := h19.2.1
      have h22 : ¬(CC J K) := h19.2.2.1
      have h23 : ¬(CC K J) := h19.2.2.2
      have h24 : CT K J B := ⟨h21, h20, h23, h22⟩
      have h25 : TI K J B := ⟨M, h24, h17, h18⟩
      have h26 : A = B := «lemma:III.13B» K G R S J F P Q A B h2 h1 h15 h25
      exact h26
    · obtain ⟨M, p, q, N, r, s, h29⟩ := id h28
      have h30 : CI J M p q := h29.2.1
      have h31 : CI K N r s := h29.2.2.1
      have h32 : OC M K := h29.2.2.2.1
      have h33 : OC N J := h29.2.2.2.2
      have h34 : TX J K B := ⟨M, p, q, N, r, s, h5, h30, h31, h32, h33⟩
      have h35 : A = B := «lemma:III.13A» J M p q K N r s A B h30 h31 h28 h34
      exact h35
  exact h37

end Euclid
