import EuclidAuto.Basic
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.29» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : ES B K C E L F) :
    EE B C E F := by
  obtain ⟨R, U, V, W, S, u, v, w, h10⟩ := id h9
  exact (show EE B C E F by bk)

end Euclid
