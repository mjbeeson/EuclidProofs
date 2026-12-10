import EuclidLean.Basic
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:RTcongruence» (A B C D E F P Q R : 𝕄) (h1 : RT A B C D E F) (h2 : EA A B C P Q R) :
    RT P Q R D E F := by
  obtain ⟨a, b, e, c, d, h3⟩ := id h1
  have h4 : SU a b c d e := h3.1
  have h5 : EA A B C a b c := h3.2.1
  have h6 : EA D E F d b e := h3.2.2
  have h7 : EA P Q R A B C := «lemma:equalanglessymmetric» A B C P Q R h2
  have h8 : EA P Q R a b c := «lemma:equalanglestransitive» P Q R A B C a b c h7 h5
  have h9 : (SU a b c d e) ∧ (EA P Q R a b c) ∧ (EA D E F d b e) := ⟨h4, h8, h6⟩
  have h10 : RT P Q R D E F := ⟨a, b, e, c, d, h4, h8, h6⟩
  exact h10

end Euclid
