import EuclidAuto.Basic
import EuclidAuto.L_PGrectangle
import EuclidAuto.L_squareparallelogram
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squarerectangle» (A B C D : 𝕄) (h1 : SQ A B C D) :
    RE A B C D := by
  have h2 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  have h3 : RR D A B := h1.2.2.2.1
  have h4 : RE A B C D := «lemma:PGrectangle» A B C D h2 h3
  exact h4

end Euclid
