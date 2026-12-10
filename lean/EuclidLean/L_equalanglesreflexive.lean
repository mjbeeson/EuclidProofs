import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglesreflexive» (A B C : 𝕄) (h1 : NC A B C) :
    EA A B C A B C := by
  have h2 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h1
  have h3 : NC C B A := «lemma:equalanglesNC» A B C C B A h2
  have h4 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h3
  have h5 : EA A B C A B C := «lemma:equalanglestransitive» A B C C B A A B C h2 h4
  exact h5

end Euclid
