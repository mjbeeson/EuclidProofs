import EuclidLean.Basic
import EuclidLean.L_centernotoncircle
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_oncircle
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:insidenoton» (J F A B P : 𝕄) (h1 : CI J F A B) (h2 : IC P J) (h3 : NE A B) :
    ¬(ON P J) := by
  have h4 : (P = F) ∨ (LT F P A B) := «lemma:insidecircle» J F A B P h1 h3 h2
  have h21 : ¬(ON P J) := by
    rcases h4 with h6 | h14
    · have h10 : ¬(ON F J) := by
        intro h7
        have h8 : NE F F := «lemma:centernotoncircle» J F A B F h1 h7
        have h9 : F = F := «cn:equalityreflexive» F
        exact h8 h9
      have h11 : F = P := «lemma:equalitysymmetric» P F h6
      have h12 : ¬(ON P J) := by subst h6; exact h10
      exact h12
    · have h19 : ¬(ON P J) := by
        intro h15
        have h16 : EE F P A B := «lemma:oncircle» J F A B P h1 h3 h15
        have h17 : LT A B A B := «lemma:lessthancongruence2» F P A B A B h14 h16
        have h18 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h17
        exact h18 h17
      exact h19
  exact h21

end Euclid
