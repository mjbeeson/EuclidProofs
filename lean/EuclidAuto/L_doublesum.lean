import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:doublesum» (A B C P Q R : 𝕄) (h1 : AS A B C A B C P Q R) :
    DA P Q R A B C := by
  obtain ⟨X, h2⟩ := id h1
  have h7 : EA P Q X X Q R := «lemma:equalanglestransitive» P Q X A B C X Q R (by bk) (by bk)
  have h9 : DA P Q R A B C := ⟨X, h7, (show BE P X R by bk), (show EA P Q X A B C by bk)⟩
  exact h9

end Euclid
