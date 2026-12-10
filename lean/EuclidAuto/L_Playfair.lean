import EuclidAuto.Basic
import EuclidAuto.L_Playfairhelper2
import EuclidAuto.L_crisscross
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfair» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) :
    CO C D E := by
  have h15 : (CR A D B C) ∨ (CR A C B D) := by
    have hf : (¬((CR A D B C) ∨ (CR A C B D))) → False := by
      intro h3
      have h4 : (¬(CR A D B C)) ∧ (¬(CR A C B D)) := ⟨fun h => h3 (Or.inl h), fun h => h3 (Or.inr (h))⟩
      have h8 : CR A C D B := «lemma:crisscross» A B D C (by bk) (by bk)
      obtain ⟨p, h9⟩ := id h8
      have h14 : CR A C B D := ⟨p, (show BE A p C by bk), (show BE B p D by bk)⟩
      exact (show ¬(CR A C B D) by bk) h14
    exact Classical.byContradiction hf
  have h30 : CO C D E := by
    rcases h15 with h17 | h20
    · have h18 : CO C D E := «lemma:Playfairhelper2» A B C D E h1 h2 h17
      exact h18
    · obtain ⟨p, h21⟩ := id h20
      have h25 : CR B D A C := ⟨p, (show BE B p D by bk), (show BE A p C by bk)⟩
      have h28 : CO C D E := «lemma:Playfairhelper2» B A C D E (by bk) (by bk) h25
      exact h28
  exact h30

end Euclid
