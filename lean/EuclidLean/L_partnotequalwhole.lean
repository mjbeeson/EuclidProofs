import EuclidLean.Basic
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:partnotequalwhole» (A B C : 𝕄) (h1 : BE A B C) :
    ¬(EE A B A C) := by
  have h2 : NE A B := («lemma:betweennotequal» A B C h1).2.1
  have h3 : NE B A := «lemma:inequalitysymmetric» A B h2
  obtain ⟨D, h4⟩ := «postulate:Euclid2» B A h3
  have h5 : BE D A B := «axiom:betweennesssymmetry» B A D h4
  have h6 : BE D A C := «lemma:3.7b» D A B C h5 h1
  have h7 : BE A B C := h1
  have h8 : NE B C := («lemma:betweennotequal» A B C h7).1
  have h11 : ¬(EE A B A C) := by
    intro h9
    have h10 : B = C := «lemma:extensionunique» D A B C h5 h6 h9
    exact h8 h10
  exact h11

end Euclid
