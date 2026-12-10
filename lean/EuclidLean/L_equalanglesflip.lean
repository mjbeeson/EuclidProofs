import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalanglesflip» (A B C D E F : 𝕄) (h1 : EA A B C D E F) :
    EA C B A F E D := by
  have h2 : NC D E F := «lemma:equalanglesNC» A B C D E F h1
  have h3 : EA D E F A B C := «lemma:equalanglessymmetric» A B C D E F h1
  have h4 : NC A B C := «lemma:equalanglesNC» D E F A B C h3
  have h7 : NC C B A := by
    have hf : (CO C B A) → False := by
      intro h5
      have h6 : CO A B C := («lemma:collinearorder» C B A h5).2.2.2.2
      exact nc_co_false h4 h6
    exact nc_of_not_co hf
  have h8 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h7
  have h9 : EA C B A D E F := «lemma:equalanglestransitive» C B A A B C D E F h8 h1
  have h10 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h2
  have h11 : EA C B A F E D := «lemma:equalanglestransitive» C B A D E F F E D h9 h10
  exact h11

end Euclid
