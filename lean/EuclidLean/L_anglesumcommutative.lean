import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglesumNC
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumcommutative» (A B C D E F a b e : 𝕄) (h1 : AS A B C D E F a b e) :
    (AS D E F A B C e b a) ∧ (AS D E F A B C a b e) := by
  obtain ⟨c, h2⟩ := id h1
  have h3 : EA A B C a b c := h2.1
  have h4 : EA D E F c b e := h2.2.1
  have h5 : BE a c e := h2.2.2
  have h6 : BE e c a := «axiom:betweennesssymmetry» a c e h5
  have h7 : EA C B A c b a := «lemma:equalanglesflip» A B C a b c h3
  have h8 : EA F E D e b c := «lemma:equalanglesflip» D E F c b e h4
  have h9 : EA e b c F E D := «lemma:equalanglessymmetric» F E D e b c h8
  have h10 : NC F E D := «lemma:equalanglesNC» e b c F E D h9
  have h11 : EA c b a C B A := «lemma:equalanglessymmetric» C B A c b a h7
  have h12 : NC C B A := «lemma:equalanglesNC» c b a C B A h11
  have h13 : EA F E D D E F := «lemma:ABCequalsCBA» F E D h10
  have h14 : EA e b c D E F := «lemma:equalanglestransitive» e b c F E D D E F h9 h13
  have h15 : EA D E F e b c := «lemma:equalanglessymmetric» e b c D E F h14
  have h16 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h12
  have h17 : EA c b a C B A := «lemma:equalanglessymmetric» C B A c b a h7
  have h18 : EA c b a A B C := «lemma:equalanglestransitive» c b a C B A A B C h17 h16
  have h19 : EA A B C c b a := «lemma:equalanglessymmetric» c b a A B C h18
  have h20 : AS F E D C B A e b a := ⟨c, h8, h7, h6⟩
  have h21 : EA c b a C B A := «lemma:equalanglessymmetric» C B A c b a h7
  have h22 : EA e b c F E D := «lemma:equalanglessymmetric» F E D e b c h8
  have h23 : NC F E D := «lemma:equalanglesNC» e b c F E D h22
  have h24 : NC C B A := «lemma:equalanglesNC» c b a C B A h21
  have h25 : NC e b a := «lemma:anglesumNC» F E D C B A e b a h20
  have h26 : EA e b a a b e := «lemma:ABCequalsCBA» e b a h25
  have h27 : (EA D E F e b c) ∧ (EA A B C c b a) ∧ (BE e c a) := ⟨h15, h19, h6⟩
  have h28 : AS D E F A B C e b a := ⟨c, h15, h19, h6⟩
  have h29 : AS D E F A B C a b e := «lemma:angleaddition2» D E F A B C e b a a b e h28 h26
  have h30 : (AS D E F A B C e b a) ∧ (AS D E F A B C a b e) := ⟨h28, h29⟩
  exact h30

end Euclid
