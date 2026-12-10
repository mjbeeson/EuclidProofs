import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_partnotequalwhole

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trichotomy2» (A B C D : 𝕄) (h1 : LT A B C D) :
    ¬(LT C D A B) := by
  obtain ⟨E, h2⟩ := id h1
  have h3 : BE C E D := h2.1
  have h4 : EE C E A B := h2.2
  have h5 : EE A B C E := «lemma:congruencesymmetric» C E A B h4
  have h13 : ¬(LT C D A B) := by
    intro h6
    have h7 : LT C D C E := «lemma:lessthancongruence» C D A B C E h6 h5
    obtain ⟨F, h8⟩ := id h7
    have h9 : BE C F E := h8.1
    have h10 : BE C F D := «lemma:3.6b» C F E D h9 h3
    have h11 : ¬(EE C F C D) := «lemma:partnotequalwhole» C F D h10
    have h12 : EE C F C D := h8.2
    exact h11 h12
  exact h13

end Euclid
