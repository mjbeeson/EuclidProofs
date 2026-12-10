import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:13» (D B C A : 𝕄) (h1 : BE D B C) (h2 : NC A B C) :
    RT C B A A B D := by
  have h5 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h7 : SU C B A A D := ⟨h5, (show BE C B D by bk)⟩
  have h9 : CO D B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h12 : CO C B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h14 : NC D B A := «lemma:NChelper» C B A D B (by bk) (by bk) h12 (by bk)
  have h18 : RT C B A A B D := ⟨C, B, D, A, A, h7, (show EA C B A C B A by bk), (show EA A B D A B D by bk)⟩
  exact h18

end Euclid
