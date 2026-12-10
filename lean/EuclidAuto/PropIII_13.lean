import EuclidAuto.Basic
import EuclidAuto.L_III_13A
import EuclidAuto.L_III_13B
import EuclidAuto.L_III_13C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.13» (J F P Q K G R S A B : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : NE F G) (h4 : CT J K A) (h5 : CT J K B) :
    A = B := by
  have h6 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := «lemma:III.13C» J F P Q K G R S A h1 h2 h3 h4
  have h37 : A = B := by
    rcases h6 with h8 | h15 | h28
    · obtain ⟨M, h9⟩ := id h8
      have h12 : TI J K B := ⟨M, h5, (show ON M J by bk), (show IC M K by bk)⟩
      have h13 : A = B := «lemma:III.13B» J F P Q K G R S A B h1 h2 h8 h12
      exact h13
    · obtain ⟨M, h16⟩ := id h15
      have h19 : (ON B J) ∧ (ON B K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h5
      have h24 : CT K J B := ⟨(show ON B K by bk), (show ON B J by bk), (show ¬(CC K J) by bk), (show ¬(CC J K) by bk)⟩
      have h25 : TI K J B := ⟨M, h24, (show ON M K by bk), (show IC M J by bk)⟩
      have h26 : A = B := «lemma:III.13B» K G R S J F P Q A B h2 h1 h15 h25
      exact h26
    · obtain ⟨M, p, q, N, r, s, h29⟩ := id h28
      have h34 : TX J K B := ⟨M, p, q, N, r, s, h5, (show CI J M p q by bk), (show CI K N r s by bk), (show OC M K by bk), (show OC N J by bk)⟩
      have h35 : A = B := «lemma:III.13A» J M p q K N r s A B (by bk) (by bk) h28 h34
      exact h35
  exact h37

end Euclid
