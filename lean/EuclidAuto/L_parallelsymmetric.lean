import EuclidAuto.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelsymmetric» (A B C D : 𝕄) (h1 : PR A B C D) :
    PR C D A B := by
  obtain ⟨a, b, c, d, m, h2⟩ := id h1
  have h3 : NE A B := h2.1
  have h4 : NE C D := h2.2.1
  have h5 : CO A B a := h2.2.2.1
  have h6 : CO A B b := h2.2.2.2.1
  have h7 : NE a b := h2.2.2.2.2.1
  have h8 : CO C D c := h2.2.2.2.2.2.1
  have h9 : CO C D d := h2.2.2.2.2.2.2.1
  have h10 : NE c d := h2.2.2.2.2.2.2.2.1
  have h11 : ¬(ME A B C D) := h2.2.2.2.2.2.2.2.2.1
  have h12 : BE a m d := h2.2.2.2.2.2.2.2.2.2.1
  have h13 : BE c m b := h2.2.2.2.2.2.2.2.2.2.2
  have h21 : ¬(ME C D A B) := by
    intro h14
    obtain ⟨P, h15⟩ := id h14
    have h16 : NE A B := h2.1
    have h17 : NE C D := h2.2.1
    have h18 : CO A B P := h15.2.2.2
    have h19 : CO C D P := h15.2.2.1
    have h20 : ME A B C D := ⟨P, h16, h17, h18, h19⟩
    exact h11 h20
  have h22 : (CO C D c) ∧ (CO C D d) ∧ (NE c d) ∧ (CO A B a) ∧ (CO A B b) ∧ (NE a b) ∧ (¬(ME C D A B)) ∧ (NE C D) ∧ (NE A B) ∧ (BE c m b) ∧ (BE a m d) := ⟨h8, h9, h10, h5, h6, h7, h21, h4, h3, h13, h12⟩
  have h23 : PR C D A B := ⟨c, d, a, b, m, h4, h3, h8, h9, h10, h5, h6, h7, h21, h13, h12⟩
  exact h23

end Euclid
