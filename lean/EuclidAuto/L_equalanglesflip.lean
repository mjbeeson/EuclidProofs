import EuclidAuto.Basic
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglesflip» (A B C D E F : 𝕄) (h1 : EA A B C D E F) :
    EA C B A F E D := by
  have h2 : NC D E F := «lemma:equalanglesNC» A B C D E F h1
  have h4 : NC A B C := «lemma:equalanglesNC» D E F A B C (by bk)
  have h7 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h5
      exact nc_co_false h4 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h9 : EA C B A D E F := «lemma:equalanglestransitive» C B A A B C D E F (by bk) h1
  have h11 : EA C B A F E D := «lemma:equalanglestransitive» C B A D E F F E D h9 (by bk)
  exact h11

end Euclid
