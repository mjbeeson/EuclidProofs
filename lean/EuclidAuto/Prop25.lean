import EuclidAuto.Basic
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop04
import EuclidAuto.Prop24
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:25» (A B C D E F : 𝕄) (h1 : TR A B C) (h2 : TR D E F) (h3 : EE A B D E) (h4 : EE A C D F) (h5 : LT E F B C) :
    AO E D F B A C := by
  have h11 : ¬(AO B A C E D F) := by
    intro h8
    have h9 : LT B C E F := «proposition:24» D E F A B C h2 h1 (by bk) (by bk) h8
    have h10 : ¬(LT E F B C) := «lemma:trichotomy2» B C E F h9
    exact h10 h5
  have h12 : NC A B C := h1
  have h15 : NC B A C := by
    have hf : (CO B A C) → False := by
      intro h13
      exact nc_co_false h12 (show CO A B C by bk)
    exact nc_of_not_co hf
  have h16 : NC D E F := h2
  have h19 : NC E D F := by
    have hf : (CO E D F) → False := by
      intro h17
      exact nc_co_false h16 (show CO D E F by bk)
    exact nc_of_not_co hf
  have h26 : ¬(EA E D F B A C) := by
    intro h20
    have h22 : EE B C E F := («proposition:04» A B D E C F h3 h4 (by bk)).1
    have h24 : LT B C B C := «lemma:lessthancongruence2» E F B C B C h5 (by bk)
    have h25 : ¬(LT B C B C) := «lemma:trichotomy2» B C B C h24
    exact h25 h24
  have h27 : AO E D F B A C := «lemma:angletrichotomy2» E D F B A C h19 h15 h26 h11
  exact h27

end Euclid
