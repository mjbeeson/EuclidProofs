import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_equalitysymmetric
import EuclidAuto.L_extension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray4» (A E B : 𝕄) (h1 : (BE A E B) ∨ (E = B) ∨ (BE A B E)) (h2 : NE A B) :
    RA A B E := by
  have h5 : NE B A := by
    intro h3
    have h4 : A = B := «lemma:equalitysymmetric» B A h3
    exact h2 h4
  obtain ⟨J, h6⟩ := «lemma:extension» B A A B h5 h2
  have h7 : BE B A J := h6.1
  have h8 : BE J A B := «axiom:betweennesssymmetry» B A J h7
  have h25 : RA A B E := by
    rcases h1 with h10 | h15 | h20
    · have h11 : BE J A B := h8
      have h12 : BE J A E := «axiom:innertransitivity» J A B E h11 h10
      have h13 : RA A B E := ⟨J, h12, h11⟩
      exact h13
    · have h16 : BE J A B := h8
      have h17 : BE J A E := by subst h15; exact h8
      have h18 : RA A B E := ⟨J, h17, h16⟩
      exact h18
    · have h21 : BE J A B := h8
      have h22 : BE J A E := «lemma:3.7b» J A B E h21 h20
      have h23 : RA A B E := ⟨J, h22, h21⟩
      exact h23
  exact h25

end Euclid
