import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.Prop01

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:11» (A C B : 𝕄) (h1 : BE A C B) :
    ∃ X, RR A C X := by
  have h2 : NE A C := («lemma:betweennotequal» A C B h1).2.1
  obtain ⟨E, h3⟩ := «lemma:extension» A C A C h2 h2
  have h4 : BE A C E := h3.1
  have h5 : EE C E A C := h3.2
  have h6 : NE A E := («lemma:betweennotequal» A C E h4).2.2
  obtain ⟨F, h7⟩ := «proposition:01» A E h6
  have h8 : EL A E F := h7.1
  have h9 : TR A E F := h7.2
  have h10 : EE E F F A := h8.2
  have h11 : EE A F F E := («lemma:doublereverse» E F F A h10).1
  have h12 : EE A F E F := («lemma:congruenceflip» A F F E h11).2.2
  have h18 : NE C F := by
    intro h13
    have h14 : CO A C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    have h15 : CO A F E := by subst h13; exact h14
    have h16 : CO A E F := («lemma:collinearorder» A F E h15).2.2.2.1
    have h17 : NC A E F := h9
    exact nc_co_false h17 h16
  have h19 : BE A C E := h3.1
  have h20 : EE C A E C := («lemma:doublereverse» C E A C h5).1
  have h21 : EE A C E C := («lemma:congruenceflip» C A E C h20).2.1
  have h22 : EE A F E F := h12
  have h23 : RR A C F := ⟨E, h19, h21, h22, h18⟩
  exact ⟨F, h23⟩

end Euclid
