import EuclidLean.Basic

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:localextension» (A B Q : 𝕄) (h1 : NE A B) (h2 : NE B Q) :
    ∃ X, (BE A B X) ∧ (EE B X B Q) := by
  have h3 : B = B := «cn:equalityreflexive» B
  obtain ⟨J, h4⟩ := «postulate:Euclid3» B Q h2
  have h5 : IC B J := ⟨B, B, Q, h4, Or.inl h3⟩
  obtain ⟨C, E, h6⟩ := «postulate:line-circle» J B B Q B A h4 h5 h1
  have h7 : BE A B E := h6.2.1
  have h8 : ON E J := h6.2.2.2.1
  have h9 : EE B E B Q := «axiom:circle-center-radius» J B B Q E h4 h8
  have h10 : (BE A B E) ∧ (EE B E B Q) := ⟨h7, h9⟩
  exact ⟨E, h10⟩

end Euclid
