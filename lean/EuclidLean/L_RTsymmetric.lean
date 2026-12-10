import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_supplementsymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:RTsymmetric» (A B C D E F : 𝕄) (h1 : RT A B C D E F) :
    RT D E F A B C := by
  obtain ⟨a, b, e, c, d, h2⟩ := id h1
  have h3 : SU a b c d e := h2.1
  have h4 : EA A B C a b c := h2.2.1
  have h5 : EA D E F d b e := h2.2.2
  have h6 : SU e b d c a := «lemma:supplementsymmetric» a b c d e h3
  have h7 : NC d b e := «lemma:equalanglesNC» D E F d b e h5
  have h8 : EA d b e e b d := «lemma:ABCequalsCBA» d b e h7
  have h9 : NC a b c := «lemma:equalanglesNC» A B C a b c h4
  have h10 : EA a b c c b a := «lemma:ABCequalsCBA» a b c h9
  have h11 : EA D E F e b d := «lemma:equalanglestransitive» D E F d b e e b d h5 h8
  have h12 : EA A B C c b a := «lemma:equalanglestransitive» A B C a b c c b a h4 h10
  have h13 : RT D E F A B C := ⟨e, b, a, d, c, h6, h11, h12⟩
  exact h13

end Euclid
