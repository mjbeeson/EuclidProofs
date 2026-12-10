import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_3_6c
import EuclidLean.L_3_7a
import EuclidLean.L_betweennotequal
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanbetween2» (E D P F : 𝕄) (h1 : LT E D E P) (h2 : BE E F D) (h3 : BE E F P) :
    BE E D P := by
  obtain ⟨Q, h4⟩ := id h1
  have h5 : BE E Q P := h4.1
  have h6 : EE E Q E D := h4.2
  have h7 : NE E F := («lemma:betweennotequal» E F P h3).2.1
  have h8 : RA E F D := «lemma:ray4» E D F (Or.inr (Or.inr (h2))) h7
  obtain ⟨S, h9⟩ := id h8
  have h10 : BE S E D := h9.1
  have h11 : BE S E F := h9.2
  have h12 : BE E Q P := h4.1
  have h13 : BE E F P := h3
  have h14 : BE S F P := «lemma:3.7a» S E F P h11 h13
  have h15 : BE S E P := «lemma:3.6b» S E F P h11 h14
  have h16 : BE S E Q := «lemma:3.6c» S E P Q h15 h12
  have h17 : RA E F Q := ⟨S, h16, h11⟩
  have h18 : Q = D := «lemma:layoffunique» E F Q D h17 h8 h6
  have h19 : BE E D P := by subst h18; exact h5
  exact h19

end Euclid
