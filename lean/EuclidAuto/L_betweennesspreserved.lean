import EuclidAuto.Basic
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_localextension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:betweennesspreserved» (A B a b C c : 𝕄) (h1 : EE A B a b) (h2 : EE A C a c) (h3 : EE B C b c) (h4 : BE A B C) :
    BE a b c := by
  have h5 : NE A B := («lemma:betweennotequal» A B C h4).2.1
  have h6 : EE A B a b := h1
  have h7 : NE a b := «axiom:nocollapse» A B a b h5 h6
  have h8 : NE B C := («lemma:betweennotequal» A B C h4).1
  have h9 : NE b c := «axiom:nocollapse» B C b c h8 h3
  obtain ⟨d, h10⟩ := «lemma:localextension» a b c h7 h9
  have h11 : BE a b d := h10.1
  have h12 : EE b d b c := h10.2
  have h13 : EE b c b d := «lemma:congruencesymmetric» b d b c h12
  have h14 : EE b c B C := «lemma:congruencesymmetric» B C b c h3
  have h15 : EE b d B C := «cn:congruencetransitive» b c b d B C h13 h14
  have h16 : EE A B a b := h1
  have h17 : EE B C b d := «lemma:congruencesymmetric» b d B C h15
  have h18 : EE B C b c := h3
  have h19 : EE A C a c := h2
  have h20 : EE C C c d := «axiom:5-line» B C b d A C a c h17 h19 h18 h4 h11 h16
  have h21 : EE c d C C := «lemma:congruencesymmetric» C C c d h20
  have h25 : c = d := by
    have hf : (NE c d) → False := by
      intro h22
      have h23 : NE C C := «axiom:nocollapse» c d C C h22 h21
      have h24 : C = C := «cn:equalityreflexive» C
      exact h23 h24
    exact Classical.byContradiction hf
  have h26 : BE a b c := by subst h25; exact h11
  exact h26

end Euclid
