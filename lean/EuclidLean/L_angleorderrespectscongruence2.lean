import EuclidLean.Basic
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderrespectscongruence2» (A B C D E F a b c : 𝕄) (h1 : AO A B C D E F) (h2 : EA a b c A B C) :
    AO a b c D E F := by
  obtain ⟨P, Q, R, h3⟩ := id h1
  have h4 : BE P Q R := h3.1
  have h5 : RA E D P := h3.2.1
  have h6 : RA E F R := h3.2.2.1
  have h7 : EA A B C D E Q := h3.2.2.2
  have h8 : EA a b c D E Q := «lemma:equalanglestransitive» a b c A B C D E Q h2 h7
  have h9 : AO a b c D E F := ⟨P, Q, R, h4, h5, h6, h8⟩
  exact h9

end Euclid
