import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidecollinear» (P Q A B C : 𝕄) (h1 : SS P Q A B) (h2 : CO A B C) (h3 : NE A C) :
    SS P Q A C := by
  obtain ⟨r, p, q, h4⟩ := id h1
  have h13 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h14 : NC A C P := «lemma:NChelper» A B P A C (by bk) h13 h2 h3
  have h15 : NC A C Q := «lemma:NChelper» A B Q A C (by bk) h13 h2 h3
  have h19 : CO A C p := «lemma:collinear4» B A C p (by bk) (by bk) (by bk)
  have h21 : CO A C q := «lemma:collinear4» B A C q (by bk) (by bk) (by bk)
  have h22 : SS P Q A C := ⟨r, p, q, h19, h21, (show BE P p r by bk), (show BE Q q r by bk), h14, h15⟩
  exact h22

end Euclid
