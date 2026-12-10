import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumassociative» (A B C D E F P Q R T U V S Y Z G H J : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : AS P Q R T U V S Y Z) (h3 : AS D E F T U V G H J) :
    AS A B C G H J S Y Z := by
  obtain ⟨X, h4⟩ := id h1
  obtain ⟨W, h8⟩ := id h2
  obtain ⟨K, h12⟩ := id h3
  have h18 : AS A B C D E F S Y W := «lemma:angleaddition2» A B C D E F P Q R S Y W (by bk) (by bk)
  obtain ⟨L, h19⟩ := id h18
  have h24 : BE S L Z := «lemma:3.6b» S L W Z (by bk) (by bk)
  have h25 : BE L W Z := «lemma:3.6a» S L W Z (by bk) (by bk)
  have h28 : AS D E F T U V L Y Z := ⟨W, (show EA D E F L Y W by bk), (show EA T U V W Y Z by bk), h25⟩
  have h32 : NC D E F := «lemma:equalanglesNC» X Q R D E F (by bk)
  have h33 : NC T U V := «lemma:equalanglesNC» K H J T U V (by bk)
  have h36 : EA G H J L Y Z := «lemma:angleaddition» D E F T U V G H J D E F T U V L Y Z (by bk) (by bk) (by bk) h28
  have h38 : AS A B C G H J S Y Z := ⟨L, (show EA A B C S Y L by bk), h36, h24⟩
  exact h38

end Euclid
