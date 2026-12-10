import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_ray2
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderNC» (A B C D E F : 𝕄) (h1 : AO A B C D E F) :
    (NC A B C) ∧ (NC D E F) := by
  obtain ⟨P, Q, R, h2⟩ := id h1
  have h8 : NC A B C := «lemma:equalanglesNC» D E Q A B C (by bk)
  have h10 : NC D E Q := «lemma:equalanglesNC» A B C D E Q (by bk)
  have h12 : CO E D P := «lemma:rayimpliescollinear» E D P (by bk)
  have h14 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h15 : NE E P := «lemma:raystrict» E D P (by bk)
  have h17 : CO E D E := Or.inr (Or.inl (show E = E by bk))
  have h19 : NC E P Q := «lemma:NChelper» E D Q E P (by bk) h17 h12 h15
  have h21 : CO P Q R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P Q R by bk)))))
  have h23 : CO P Q P := Or.inr (Or.inl (show P = P by bk))
  have h25 : NC P R E := «lemma:NChelper» P Q E P R (by bk) h23 h21 (by bk)
  have h27 : CO E F R := «lemma:rayimpliescollinear» E F R (by bk)
  have h30 : CO E R E := Or.inr (Or.inl (show E = E by bk))
  have h31 : NE E F := «lemma:ray2» E F R (by bk)
  have h32 : NC E F P := «lemma:NChelper» E R P E F (by bk) h30 (by bk) h31
  have h35 : CO E P E := Or.inr (Or.inl (show E = E by bk))
  have h38 : NC E D F := «lemma:NChelper» E P F E D (by bk) h35 (by bk) (by bk)
  exact (show (NC A B C) ∧ (NC D E F) by bk)

end Euclid
