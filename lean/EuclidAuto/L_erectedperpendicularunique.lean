import EuclidAuto.Basic
import EuclidAuto.L_10_12
import EuclidAuto.L_8_3
import EuclidAuto.L_layoff
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.Prop07
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:erectedperpendicularunique» (A B C E : 𝕄) (h1 : RR A B C) (h2 : RR A B E) (h3 : SS C E A B) :
    RA B C E := by
  obtain ⟨D, h4⟩ := id h1
  obtain ⟨v1_X, h6'⟩ := id h2
  have h6 : NE B E := h6'.2.2.2
  obtain ⟨H, h7⟩ := «lemma:layoff» B E B C h6 (by bk)
  have h11 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h12 : SS C H A B := «lemma:sameside2» C E A B B H h3 h11 (by bk)
  have h13 : RR A B H := «lemma:8.3» A B E H h2 (by bk)
  have h15 : EE A C A H := «lemma:10.12» A B C H h1 h13 (by bk)
  have h21 : NE A B := by
    intro h18
    have h19 : CO A B C := Or.inl h18
    have h20 : NC A B C := «lemma:rightangleNC» A B C h1
    exact nc_co_false h20 h19
  have h22 : C = H := «proposition:07» A B C H h21 (by bk) (by bk) h12
  have h23 : RA B E C := by have hr := (show RA B E H by bk); subst h22; exact hr
  have h24 : RA B C E := «lemma:ray5» B E C h23
  exact h24

end Euclid
