import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplementofright» (A B C D F : 𝕄) (h1 : SU A B C D F) (h2 : RR A B C) :
    (RR F B D) ∧ (RR D B F) := by
  have h3 : (RA B C D) ∧ (BE A B F) := h1
  have h4 : RA B C D := h3.1
  have h5 : BE A B F := h3.2
  have h6 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h7 : NE B F := («lemma:betweennotequal» A B F h5).1
  have h8 : NE F B := «lemma:inequalitysymmetric» B F h7
  have h9 : RR F B C := «lemma:collinearright» A B C F h2 h6 h8
  have h10 : RR F B D := «lemma:8.3» F B C D h9 h4
  have h11 : RR D B F := «lemma:8.2» F B D h10
  have h12 : (RR F B D) ∧ (RR D B F) := ⟨h10, h11⟩
  exact h12

end Euclid
