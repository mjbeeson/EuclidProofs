import EuclidAuto.Basic
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.Prop01
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:11» (A C B : 𝕄) (h1 : BE A C B) :
    ∃ X, RR A C X := by
  obtain ⟨E, h3⟩ := «lemma:extension» A C A C (by bk) (by bk)
  obtain ⟨F, h7⟩ := «proposition:01» A E (by bk)
  have h10 : EE E F F A := (show EL A E F by bk).2
  have h11 : EE A F F E := («lemma:doublereverse» E F F A h10).1
  have h18 : NE C F := by
    intro h13
    have h14 : CO A C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C E by bk)))))
    have h15 : CO A F E := by subst h13; exact h14
    have h17 : NC A E F := (show TR A E F by bk)
    exact nc_co_false h17 (show CO A E F by bk)
  have h20 : EE C A E C := («lemma:doublereverse» C E A C (by bk)).1
  have h23 : RR A C F := ⟨E, (show BE A C E by bk), (show EE A C E C by bk), (show EE A F E F by bk), h18⟩
  exact ⟨F, h23⟩

end Euclid
