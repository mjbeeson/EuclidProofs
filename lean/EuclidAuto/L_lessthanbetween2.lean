import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_6c
import EuclidAuto.L_3_7a
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessthanbetween2» (E D P F : 𝕄) (h1 : LT E D E P) (h2 : BE E F D) (h3 : BE E F P) :
    BE E D P := by
  obtain ⟨Q, h4⟩ := id h1
  have h8 : RA E F D := «lemma:ray4» E D F (Or.inr (Or.inr (h2))) (by bk)
  obtain ⟨S, h9⟩ := id h8
  have h14 : BE S F P := «lemma:3.7a» S E F P (by bk) (by bk)
  have h15 : BE S E P := «lemma:3.6b» S E F P (by bk) h14
  have h16 : BE S E Q := «lemma:3.6c» S E P Q h15 (by bk)
  have h17 : RA E F Q := ⟨S, h16, (show BE S E F by bk)⟩
  have h18 : Q = D := «lemma:layoffunique» E F Q D h17 h8 (by bk)
  have h19 : BE E D P := by have hr := (show BE E Q P by bk); subst h18; exact hr
  exact h19

end Euclid
