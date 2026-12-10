import EuclidLean.Basic
import EuclidLean.L_PGadd

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TWunique» (A B C D a b c d P Q R S p q r s : 𝕄) (h1 : TW A B C D a b c d P Q R S) (h2 : TW A B C D a b c d p q r s) :
    EF P Q R S p q r s := by
  obtain ⟨K, L, M, N, I, J, h3⟩ := id h1
  have h4 : PG K L M N := h3.1
  have h5 : BE K I L := h3.2.1
  have h6 : BE N J M := h3.2.2.1
  have h7 : PG K I J N := h3.2.2.2.1
  have h8 : PG I L M J := h3.2.2.2.2.1
  have h9 : EF K I J N A B C D := h3.2.2.2.2.2.1
  have h10 : EF I L M J a b c d := h3.2.2.2.2.2.2.1
  have h11 : EF K L M N P Q R S := h3.2.2.2.2.2.2.2
  obtain ⟨t, u, v, w, x, y, h12⟩ := id h2
  have h13 : PG t u v w := h12.1
  have h14 : BE t x u := h12.2.1
  have h15 : BE w y v := h12.2.2.1
  have h16 : PG t x y w := h12.2.2.2.1
  have h17 : PG x u v y := h12.2.2.2.2.1
  have h18 : EF t x y w A B C D := h12.2.2.2.2.2.1
  have h19 : EF x u v y a b c d := h12.2.2.2.2.2.2.1
  have h20 : EF t u v w p q r s := h12.2.2.2.2.2.2.2
  have h21 : EF A B C D t x y w := «axiom:EFsymmetric» t x y w A B C D h18
  have h22 : EF K I J N t x y w := «axiom:EFtransitive» K I J N A B C D t x y w h9 h21
  have h23 : EF a b c d x u v y := «axiom:EFsymmetric» x u v y a b c d h19
  have h24 : EF I L M J x u v y := «axiom:EFtransitive» I L M J a b c d x u v y h10 h23
  have h25 : EF K L M N t u v w := «lemma:PGadd» K L M N I J t u v w x y h4 h5 h6 h7 h8 h13 h14 h15 h16 h17 h22 h24
  have h26 : EF P Q R S K L M N := «axiom:EFsymmetric» K L M N P Q R S h11
  have h27 : EF P Q R S t u v w := «axiom:EFtransitive» P Q R S K L M N t u v w h26 h25
  have h28 : EF P Q R S p q r s := «axiom:EFtransitive» P Q R S t u v w p q r s h27 h20
  exact h28

end Euclid
