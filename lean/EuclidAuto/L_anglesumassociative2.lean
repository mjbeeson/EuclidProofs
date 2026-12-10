import EuclidAuto.Basic
import EuclidAuto.L_anglesumassociative
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumassociative2» (D E F G H J X Y Z A B C R S T U V W L M N : 𝕄) (h1 : AS D E F G H J X Y Z) (h2 : AS A B C X Y Z R S T) (h3 : AS A B C D E F U V W) (h4 : AS G H J A B C L M N) :
    AS U V W G H J R S T := by
  have h5 : AS X Y Z A B C R S T := («lemma:anglesumcommutative» A B C X Y Z R S T h2).2
  have h6 : AS D E F L M N R S T := «lemma:anglesumassociative» D E F G H J X Y Z A B C R S T L M N h1 h5 h4
  have h7 : AS L M N D E F R S T := («lemma:anglesumcommutative» D E F L M N R S T h6).2
  have h8 : AS G H J U V W R S T := «lemma:anglesumassociative» G H J A B C L M N D E F R S T U V W h4 h7 h3
  have h9 : AS U V W G H J R S T := («lemma:anglesumcommutative» G H J U V W R S T h8).2
  exact h9

end Euclid
