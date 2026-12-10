import EuclidLean.Basic
import EuclidLean.L_Playfairhelper2
import EuclidLean.L_crisscross
import EuclidLean.L_parallelflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfair» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) :
    CO C D E := by
  have h15 : (CR A D B C) ∨ (CR A C B D) := by
    have hf : (¬((CR A D B C) ∨ (CR A C B D))) → False := by
      intro h3
      have h4 : (¬(CR A D B C)) ∧ (¬(CR A C B D)) := ⟨fun h => h3 (Or.inl h), fun h => h3 (Or.inr (h))⟩
      have h5 : ¬(CR A D B C) := h4.1
      have h6 : ¬(CR A C B D) := h4.2
      have h7 : PR A B D C := («lemma:parallelflip» A B C D h1).2.1
      have h8 : CR A C D B := «lemma:crisscross» A B D C h7 h5
      obtain ⟨p, h9⟩ := id h8
      have h10 : BE A p C := h9.1
      have h11 : BE D p B := h9.2
      have h12 : BE B p D := «axiom:betweennesssymmetry» D p B h11
      have h13 : (BE A p C) ∧ (BE B p D) := ⟨h10, h12⟩
      have h14 : CR A C B D := ⟨p, h10, h12⟩
      exact h6 h14
    exact Classical.byContradiction hf
  have h30 : CO C D E := by
    rcases h15 with h17 | h20
    · have h18 : CO C D E := «lemma:Playfairhelper2» A B C D E h1 h2 h17
      exact h18
    · obtain ⟨p, h21⟩ := id h20
      have h22 : BE A p C := h21.1
      have h23 : BE B p D := h21.2
      have h24 : (BE B p D) ∧ (BE A p C) := ⟨h23, h22⟩
      have h25 : CR B D A C := ⟨p, h23, h22⟩
      have h26 : PR B A C D := («lemma:parallelflip» A B C D h1).1
      have h27 : PR B A C E := («lemma:parallelflip» A B C E h2).1
      have h28 : CO C D E := «lemma:Playfairhelper2» B A C D E h26 h27 h25
      exact h28
  exact h30

end Euclid
