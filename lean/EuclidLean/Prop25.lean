import EuclidLean.Basic
import EuclidLean.L_angletrichotomy2
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_trichotomy2
import EuclidLean.Prop04
import EuclidLean.Prop24

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:25» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : LT E F B C) :
    AO E D F B A C := by
  have h6 : EE D E A B := «lemma:congruencesymmetric» A B D E h3
  have h7 : EE D F A C := «lemma:congruencesymmetric» A C D F h4
  have h11 : ¬(AO B A C E D F) := by
    intro h8
    have h9 : LT B C E F := «proposition:24» D E F A B C h2 h1 h6 h7 h8
    have h10 : ¬(LT E F B C) := «lemma:trichotomy2» B C E F h9
    exact h10 h5
  have h12 : NC A B C := h1
  have h15 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h13
      have h14 : CO A B C := («lemma:collinearorder» B A C h13).1
      exact nc_co_false h12 h14
    exact nc_of_not_co hf
  have h16 : NC D E F := h2
  have h19 : NC E D F := by
    have hf : (CO E D F) → False := by
      intro h17
      have h18 : CO D E F := («lemma:collinearorder» E D F h17).1
      exact nc_co_false h16 h18
    exact nc_of_not_co hf
  have h26 : ¬(EA E D F B A C) := by
    intro h20
    have h21 : EA B A C E D F := «lemma:equalanglessymmetric» E D F B A C h20
    have h22 : EE B C E F := («proposition:04» A B D E C F h3 h4 h21).1
    have h23 : EE E F B C := «lemma:congruencesymmetric» B C E F h22
    have h24 : LT B C B C := «lemma:lessthancongruence2» E F B C B C h5 h23
    have h25 : ¬(LT B C B C) := «lemma:trichotomy2» B C B C h24
    exact h25 h24
  have h27 : AO E D F B A C := «lemma:angletrichotomy2» E D F B A C h19 h15 h26 h11
  exact h27

end Euclid
