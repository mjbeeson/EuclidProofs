import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalanglesNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumNC» (A B C D E F P Q R : 𝕄) (h1 : AS A B C D E F P Q R) :
    NC P Q R := by
  obtain ⟨X, h2⟩ := id h1
  have h6 : NC P Q X := «lemma:equalanglesNC» A B C P Q X (by bk)
  have h8 : CO P X R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P X R by bk)))))
  have h10 : CO P X P := Or.inr (Or.inl (show P = P by bk))
  have h12 : NC P R Q := «lemma:NChelper» P X Q P R (by bk) h10 h8 (by bk)
  exact (show NC P Q R by bk)

end Euclid
