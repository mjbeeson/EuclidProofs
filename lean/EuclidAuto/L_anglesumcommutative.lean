import EuclidAuto.Basic
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumcommutative» (A B C D E F a b e : 𝕄) (h1 : AS A B C D E F a b e) :
    (AS D E F A B C e b a) ∧ (AS D E F A B C a b e) := by
  obtain ⟨c, h2⟩ := id h1
  have h7 : EA C B A c b a := «lemma:equalanglesflip» A B C a b c (by bk)
  have h8 : EA F E D e b c := «lemma:equalanglesflip» D E F c b e (by bk)
  have h10 : NC F E D := «lemma:equalanglesNC» e b c F E D (by bk)
  have h12 : NC C B A := «lemma:equalanglesNC» c b a C B A (by bk)
  have h14 : EA e b c D E F := «lemma:equalanglestransitive» e b c F E D D E F (by bk) (by bk)
  have h18 : EA c b a A B C := «lemma:equalanglestransitive» c b a C B A A B C (by bk) (by bk)
  have h20 : AS F E D C B A e b a := ⟨c, h8, h7, (show BE e c a by bk)⟩
  have h23 : NC F E D := «lemma:equalanglesNC» e b c F E D (by bk)
  have h24 : NC C B A := «lemma:equalanglesNC» c b a C B A (by bk)
  have h25 : NC e b a := «lemma:anglesumNC» F E D C B A e b a h20
  have h28 : AS D E F A B C e b a := ⟨c, (show EA D E F e b c by bk), (show EA A B C c b a by bk), (show BE e c a by bk)⟩
  have h29 : AS D E F A B C a b e := «lemma:angleaddition2» D E F A B C e b a a b e h28 (by bk)
  exact (show (AS D E F A B C e b a) ∧ (AS D E F A B C a b e) by bk)

end Euclid
