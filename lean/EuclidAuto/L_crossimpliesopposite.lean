import EuclidAuto.Basic
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossimpliesopposite» (A B C D : 𝕄) (h1 : CR A B C D) (h2 : NC A C D) :
    (OS A C D B) ∧ (OS A D C B) ∧ (OS B C D A) ∧ (OS B D C A) := by
  obtain ⟨M, h3⟩ := id h1
  have h6 : CO C M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C M D by bk)))))
  have h10 : OS A C D B := ⟨M, (show BE A M B by bk), (show CO C D M by bk), (show NC C D A by bk)⟩
  have h12 : OS A D C B := ⟨M, (show BE A M B by bk), (show CO D C M by bk), (show NC D C A by bk)⟩
  have h13 : OS B C D A := «lemma:oppositesidesymmetric» A C D B h10
  have h14 : OS B D C A := «lemma:oppositesidesymmetric» A D C B h12
  exact (show (OS A C D B) ∧ (OS A D C B) ∧ (OS B C D A) ∧ (OS B D C A) by bk)

end Euclid
