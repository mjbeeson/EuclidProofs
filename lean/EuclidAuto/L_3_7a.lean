import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_extensionunique
import EuclidAuto.L_localextension

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:3.7a» (A B C D : 𝕄) (h1 : BE A B C) (h2 : BE B C D) :
    BE A C D := by
  have h3 : NE A C := («lemma:betweennotequal» A B C h1).2.2
  have h4 : NE C D := («lemma:betweennotequal» B C D h2).1
  obtain ⟨E, h5⟩ := «lemma:localextension» A C D h3 h4
  have h6 : BE A C E := h5.1
  have h7 : EE C E C D := h5.2
  have h8 : EE C D C E := «lemma:congruencesymmetric» C E C D h7
  have h9 : BE B C E := «lemma:3.6a» A B C E h1 h6
  have h10 : D = E := «lemma:extensionunique» B C D E h2 h9 h8
  have h11 : BE A C D := by subst h10; exact h6
  exact h11

end Euclid
