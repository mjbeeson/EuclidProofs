import EuclidAuto.Basic
import EuclidAuto.L_radiiequal
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.03A» (J E A C D B F : 𝕄) (h1 : CI J E E A) (h2 : ON C J) (h3 : ON D J) (h4 : ON A J) (h5 : ON B J) (h6 : MI A F B) (h7 : NC A B E) :
    (RR A F E) ∧ (RR B F E) := by
  have h8 : EE E A E B := «lemma:radiiequal» J E E A A B h1 h4 h5
  have h9 : EE A F F B := h6.2
  have h10 : BE A F B := h6.1
  have h11 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h16 : NE E F := by
    intro h14
    have h15 : NC A B F := by subst h14; exact h7
    exact nc_co_false h15 (show CO A B F by bk)
  have h19 : RR A F E := ⟨B, h10, (show EE A F B F by bk), (show EE A E B E by bk), (show NE F E by bk)⟩
  have h23 : RR B F E := ⟨A, (show BE B F A by bk), (show EE B F A F by bk), (show EE B E A E by bk), (show NE F E by bk)⟩
  exact (show (RR A F E) ∧ (RR B F E) by bk)

end Euclid
