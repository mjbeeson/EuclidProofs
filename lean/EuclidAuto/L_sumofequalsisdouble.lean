import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sumofequalsisdouble» (A B C a b c P Q R : 𝕄) (h1 : EA A B C a b c) (h2 : AS A B C a b c P Q R) :
    DA P Q R A B C := by
  obtain ⟨X, h3⟩ := id h2
  have h9 : EA P Q X a b c := «lemma:equalanglestransitive» P Q X A B C a b c (by bk) h1
  have h10 : EA P Q X X Q R := «lemma:equalanglestransitive» P Q X a b c X Q R h9 (by bk)
  have h12 : DA P Q R A B C := ⟨X, h10, (show BE P X R by bk), (show EA P Q X A B C by bk)⟩
  exact h12

end Euclid
