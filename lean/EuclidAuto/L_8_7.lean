import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_droppedperpendicularunique
import EuclidAuto.L_extension
import EuclidAuto.L_extensionunique
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.7» (C B A : 𝕄) (h1 : RR C B A) :
    ¬(RR A C B) := by
  have h2 : RR A B C := «lemma:8.2» C B A h1
  obtain ⟨v1_X, h3'⟩ := id h2
  have h3 : NE B C := h3'.2.2.2
  obtain ⟨E, h5⟩ := «lemma:extension» B C C B h3 (by bk)
  have h8 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C E by bk)))))
  have h10 : RR A B C := «lemma:8.2» C B A h1
  have h11 : RA B C E := «lemma:ray4» B E C (Or.inr (Or.inr ((show BE B C E by bk)))) h3
  have h12 : RR A B E := «lemma:8.3» A B C E h10 h11
  have h13 : RR E B A := «lemma:8.2» A B E h12
  have h35 : ¬(RR A C B) := by
    intro h14
    have h15 : RR B C A := «lemma:8.2» A C B h14
    obtain ⟨F, h16⟩ := id h15
    have h25 : EE C F C E := «lemma:congruencetransitive» C F B C C E (by bk) (by bk)
    have h26 : F = E := «lemma:extensionunique» B C F E (by bk) (by bk) h25
    have h29 : EE E A B A := by have hr := (show EE F A B A by bk); subst h26; exact hr
    have h32 : RR E C A := ⟨B, (show BE E C B by bk), (show EE E C B C by bk), h29, (show NE C A by bk)⟩
    have h34 : C = B := «lemma:droppedperpendicularunique» E C A B h32 (by bk) (by bk)
    exact (show NE C B by bk) h34
  exact h35

end Euclid
