import EuclidAuto.Basic
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_ray4
import EuclidAuto.L_supplements
import EuclidAuto.Prop05
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:05b» (A B C F G : 𝕄) (h1 : IS A B C) (h2 : BE A B F) (h3 : BE A C G) :
    EA C B F B C G := by
  have h4 : EA A B C A C B := «proposition:05» A B C h1
  have h6 : NC A C B := «lemma:equalanglesNC» A B C A C B h4
  have h10 : NE B C := by
    intro h7
    have h8 : CO A B C := Or.inr (Or.inr (Or.inl h7))
    exact nc_co_false h6 (show CO A C B by bk)
  have h12 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) h10
  have h14 : SU A B C C F := ⟨h12, h2⟩
  have h16 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h18 : SU A C B B G := ⟨h16, h3⟩
  have h19 : EA C B F B C G := «lemma:supplements» A B C A C B C F B G h4 h14 h18
  exact h19

end Euclid
