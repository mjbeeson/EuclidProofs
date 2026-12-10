import EuclidLean.Basic
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearparallel» (A B c d C : 𝕄) (h1 : PR A B c d) (h2 : CO c d C) (h3 : NE C d) :
    PR A B C d := by
  obtain ⟨a, b, p, q, R, h4⟩ := id h1
  have h5 : NE A B := h4.1
  have h6 : NE c d := h4.2.1
  have h7 : CO A B a := h4.2.2.1
  have h8 : CO A B b := h4.2.2.2.1
  have h9 : NE a b := h4.2.2.2.2.1
  have h10 : CO c d q := h4.2.2.2.2.2.2.1
  have h11 : NE p q := h4.2.2.2.2.2.2.2.1
  have h12 : ¬(ME A B c d) := h4.2.2.2.2.2.2.2.2.1
  have h13 : BE a R q := h4.2.2.2.2.2.2.2.2.2.1
  have h14 : BE p R b := h4.2.2.2.2.2.2.2.2.2.2
  have h15 : CO c d p := h4.2.2.2.2.2.1
  have h16 : CO d C p := «lemma:collinear4» c d C p h2 h15 h6
  have h17 : CO C d p := («lemma:collinearorder» d C p h16).1
  have h18 : CO d C q := «lemma:collinear4» c d C q h2 h10 h6
  have h19 : CO C d q := («lemma:collinearorder» d C q h18).1
  have h29 : ¬(ME A B C d) := by
    intro h20
    obtain ⟨E, h21⟩ := id h20
    have h22 : CO A B E := h21.2.2.1
    have h23 : CO C d E := h21.2.2.2
    have h24 : CO C d c := («lemma:collinearorder» c d C h2).2.2.2.2
    have h25 : CO d E c := «lemma:collinear4» C d E c h23 h24 h3
    have h26 : CO c d E := («lemma:collinearorder» d E c h25).2.2.1
    have h27 : (NE A B) ∧ (NE c d) ∧ (CO A B E) ∧ (CO c d E) := ⟨h5, h6, h22, h26⟩
    have h28 : ME A B c d := ⟨E, h5, h6, h22, h26⟩
    exact h12 h28
  have h30 : (NE A B) ∧ (NE C d) ∧ (CO A B a) ∧ (CO A B b) ∧ (NE a b) ∧ (CO C d p) ∧ (CO C d q) ∧ (NE p q) ∧ (¬(ME A B C d)) ∧ (BE a R q) ∧ (BE p R b) := ⟨h5, h3, h7, h8, h9, h17, h19, h11, h29, h13, h14⟩
  have h31 : PR A B C d := ⟨a, b, p, q, R, h5, h3, h7, h8, h9, h17, h19, h11, h29, h13, h14⟩
  exact h31

end Euclid
