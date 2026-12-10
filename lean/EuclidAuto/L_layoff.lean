import EuclidAuto.Basic
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_equalitysymmetric
import EuclidAuto.L_extension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:layoff» (A B C D : 𝕄) (h1 : NE A B) (h2 : NE C D) :
    ∃ X, (RA A B X) ∧ (EE A X C D) := by
  have h5 : NE B A := by
    intro h3
    have h4 : A = B := «lemma:equalitysymmetric» B A h3
    exact h1 h4
  obtain ⟨E, h6⟩ := «lemma:extension» B A C D h5 h2
  have h7 : BE B A E := h6.1
  have h8 : BE E A B := «axiom:betweennesssymmetry» B A E h7
  have h9 : NE E A := («lemma:betweennotequal» E A B h8).2.1
  have h10 : BE E A B := «axiom:betweennesssymmetry» B A E h7
  obtain ⟨P, h11⟩ := «lemma:extension» E A C D h9 h2
  have h12 : BE E A P := h11.1
  have h13 : EE A P C D := h11.2
  have h14 : RA A B P := ⟨E, h12, h10⟩
  have h15 : (RA A B P) ∧ (EE A P C D) := ⟨h14, h13⟩
  exact ⟨P, h15⟩

end Euclid
