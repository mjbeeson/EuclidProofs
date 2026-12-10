import EuclidLean.Basic
import EuclidLean.L_ray1
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:tworays» (A B C : 𝕄) (h1 : RA A B C) (h2 : RA B A C) :
    BE A C B := by
  have h3 : NE B C := «lemma:raystrict» B A C h2
  have h4 : NE A C := «lemma:raystrict» A B C h1
  have h5 : (BE A C B) ∨ (B = C) ∨ (BE A B C) := «lemma:ray1» A B C h1
  have h6 : (BE A C B) ∨ (BE A B C) := Or.elim h5 (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h3 h)) (fun h => (fun h => Or.inr (h)) h))
  have h7 : (BE B C A) ∨ (A = C) ∨ (BE B A C) := «lemma:ray1» B A C h2
  have h8 : (BE B C A) ∨ (BE B A C) := Or.elim h7 (fun h => Or.inl h) (fun h => Or.elim h (fun h => False.elim (h4 h)) (fun h => (fun h => Or.inr (h)) h))
  have h25 : BE A C B := by
    rcases h6 with h10 | h12
    · exact h10
    · have h23 : BE A C B := by
        rcases h8 with h14 | h17
        · have h15 : BE A C B := «axiom:betweennesssymmetry» B C A h14
          exact h15
        · have h21 : BE A C B := by
            have hf : (¬(BE A C B)) → False := by
              intro h18
              have h19 : BE A B A := «axiom:innertransitivity» A B C A h12 h17
              have h20 : ¬(BE A B A) := «axiom:betweennessidentity» A B
              exact h20 h19
            exact Classical.byContradiction hf
          exact h21
      exact h23
  exact h25

end Euclid
