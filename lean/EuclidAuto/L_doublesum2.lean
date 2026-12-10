import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:doublesum2» (P Q R A B C : 𝕄) (h1 : DA P Q R A B C) :
    AS A B C A B C P Q R := by
  obtain ⟨X, h2⟩ := id h1
  have h7 : EA A B C X Q R := «lemma:equalanglestransitive» A B C P Q X X Q R (by bk) (by bk)
  have h9 : AS A B C A B C P Q R := ⟨X, (show EA A B C P Q X by bk), h7, (show BE P X R by bk)⟩
  exact h9

end Euclid
