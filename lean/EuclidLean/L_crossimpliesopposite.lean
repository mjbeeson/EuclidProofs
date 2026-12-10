import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_collinearorder
import EuclidLean.L_oppositesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossimpliesopposite» (A B C D : 𝕄) (h1 : CR A B C D) (h2 : NC A C D) :
    (OS A C D B) ∧ (OS A D C B) ∧ (OS B C D A) ∧ (OS B D C A) := by
  obtain ⟨M, h3⟩ := id h1
  have h4 : BE A M B := h3.1
  have h5 : BE C M D := h3.2
  have h6 : CO C M D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h7 : CO C D M := («lemma:collinearorder» C M D h6).2.2.2.1
  have h8 : NC C D A := («lemma:NCorder» A C D h2).2.1
  have h9 : NC D C A := («lemma:NCorder» C D A h8).1
  have h10 : OS A C D B := ⟨M, h4, h7, h8⟩
  have h11 : CO D C M := («lemma:collinearorder» C D M h7).1
  have h12 : OS A D C B := ⟨M, h4, h11, h9⟩
  have h13 : OS B C D A := «lemma:oppositesidesymmetric» A C D B h10
  have h14 : OS B D C A := «lemma:oppositesidesymmetric» A D C B h12
  have h15 : (OS A C D B) ∧ (OS A D C B) ∧ (OS B C D A) ∧ (OS B D C A) := ⟨h10, h12, h13, h14⟩
  exact h15

end Euclid
