import EuclidAuto.Basic
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.Prop02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:extension» (A B P Q : 𝕄) (h1 : NE A B) (h2 : NE P Q) :
    ∃ X, (BE A B X) ∧ (EE B X P Q) := by
  have h3 : B = B := «cn:equalityreflexive» B
  obtain ⟨D, h15⟩ : ∃ D, EE B D P Q := by
    have hor : (B = P) ∨ (NE B P) := Classical.byCases (fun h : B = P => Or.inl h) (fun h => Or.inr h)
    rcases hor with h5 | h12
    · have h6 : NE Q P := «lemma:inequalitysymmetric» P Q h2
      have h7 : NE Q B := by subst h5; exact h6
      have h8 : NE B Q := «lemma:inequalitysymmetric» Q B h7
      obtain ⟨D, h9⟩ := «proposition:02» B Q P h8 h6
      have h10 : EE B D P Q := («lemma:congruenceflip» B D Q P h9).2.2
      exact ⟨D, h10⟩
    · obtain ⟨D, h13⟩ := «proposition:02» B P Q h12 h2
      exact ⟨D, h13⟩
  have h16 : EE P Q B D := «lemma:congruencesymmetric» B D P Q h15
  have h17 : NE B D := «axiom:nocollapse» P Q B D h2 h16
  obtain ⟨J, h18⟩ := «postulate:Euclid3» B D h17
  have h19 : IC B J := ⟨B, B, D, h18, Or.inl h3⟩
  obtain ⟨C, E, h20⟩ := «postulate:line-circle» J B B D B A h18 h19 h1
  have h21 : BE A B E := h20.2.1
  have h22 : ON E J := h20.2.2.2.1
  have h23 : EE B E B D := «axiom:circle-center-radius» J B B D E h18 h22
  have h24 : EE B E P Q := «lemma:congruencetransitive» B E B D P Q h23 h15
  have h25 : (BE A B E) ∧ (EE B E P Q) := ⟨h21, h24⟩
  exact ⟨E, h25⟩

end Euclid
