import EuclidAuto.Basic
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_supplementsymmetric
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:RTsymmetric» (A B C D E F : 𝕄) (h1 : RT A B C D E F) :
    RT D E F A B C := by
  obtain ⟨a, b, e, c, d, h2⟩ := id h1
  have h6 : SU e b d c a := «lemma:supplementsymmetric» a b c d e (by bk)
  have h7 : NC d b e := «lemma:equalanglesNC» D E F d b e (by bk)
  have h9 : NC a b c := «lemma:equalanglesNC» A B C a b c (by bk)
  have h11 : EA D E F e b d := «lemma:equalanglestransitive» D E F d b e e b d (by bk) (by bk)
  have h12 : EA A B C c b a := «lemma:equalanglestransitive» A B C a b c c b a (by bk) (by bk)
  have h13 : RT D E F A B C := ⟨e, b, a, d, c, h6, h11, h12⟩
  exact h13

end Euclid
