import EuclidAuto.Basic
import EuclidAuto.L_PGadd
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWunique» (A B C D a b c d P Q R S p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW A B C D a b c d p q r s) :
    EF P Q R S p q r s := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h21 : EF A B C D t x y w := «axiom:EFsymmetric» t x y w A B C D (by bk)
  have h22 : EF K I J N t x y w := «axiom:EFtransitive» K I J N A B C D t x y w (by bk) h21
  have h23 : EF a b c d x u v y := «axiom:EFsymmetric» x u v y a b c d (by bk)
  have h24 : EF I L M J x u v y := «axiom:EFtransitive» I L M J a b c d x u v y (by bk) h23
  have h25 : EF K L M N t u v w := «lemma:PGadd» K L M N I J t u v w x y (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h22 h24
  have h26 : EF P Q R S K L M N := «axiom:EFsymmetric» K L M N P Q R S (by bk)
  have h27 : EF P Q R S t u v w := «axiom:EFtransitive» P Q R S K L M N t u v w h26 h25
  have h28 : EF P Q R S p q r s := «axiom:EFtransitive» P Q R S t u v w p q r s h27 (by bk)
  exact h28

end Euclid
