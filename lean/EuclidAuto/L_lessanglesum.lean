import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderNC
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessanglesum» (H G A P : 𝕄) (h1 : AO H G A H G P) (h2 : SS A P G H) :
    AS H G A A G P H G P := by
  have h3 : NC H G A := («lemma:angleorderNC» H G A H G P h1).1
  have h4 : NC H G P := («lemma:angleorderNC» H G A H G P h1).2
  have h9 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h12 : RA G P P := «lemma:ray4» G P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  obtain ⟨X, h13⟩ := «lemma:crossbar2» H G A P H P h1 h2 h9 h12
  have h18 : EA H G A H G X := «lemma:equalangleshelper» H G A H G A H X (by bk) h9 (by bk)
  have h20 : CO P H X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P X H by bk))))))
  have h21 : CO P H P := Or.inr (Or.inl (show P = P by bk))
  have h24 : NC X P G := «lemma:NChelper» P H G X P (by bk) h20 h21 (by bk)
  have h27 : RA G X A := «lemma:ray5» G A X (by bk)
  have h28 : EA X G P A G P := «lemma:equalangleshelper» X G P X G P A P (by bk) h27 h12
  have h30 : AS H G A A G P H G P := ⟨X, h18, (show EA A G P X G P by bk), (show BE H X P by bk)⟩
  exact h30

end Euclid
