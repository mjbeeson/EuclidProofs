import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_lessthanadditive
import EuclidLean.L_lessthancongruence
import EuclidLean.L_trichotomy1
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ttcancel» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) (h2 : EE C D G H) :
    LT E F A B := by
  obtain ⟨X, h3⟩ := id h1
  have h4 : BE E F X := h3.1
  have h5 : EE F X G H := h3.2.1
  have h6 : TG A B C D E X := h3.2.2
  obtain ⟨Y, h7⟩ := id h6
  have h8 : BE A B Y := h7.1
  have h9 : EE B Y C D := h7.2.1
  have h10 : LT E X A Y := h7.2.2
  have h11 : EE G H C D := «lemma:congruencesymmetric» C D G H h2
  have h12 : EE F X C D := «lemma:congruencetransitive» F X G H C D h5 h11
  have h13 : EE C D F X := «lemma:congruencesymmetric» F X C D h12
  have h14 : EE B Y F X := «lemma:congruencetransitive» B Y C D F X h9 h13
  have h15 : NE E F := («lemma:betweennotequal» E F X h4).2.1
  have h16 : NE A B := («lemma:betweennotequal» A B Y h8).2.1
  have h27 : LT E F A B := by
    have hf : (¬(LT E F A B)) → False := by
      intro h17
      have h21 : ¬(LT A B E F) := by
        intro h18
        have h19 : LT A Y E X := «lemma:lessthanadditive» A B E F Y X h18 h8 h4 h14
        have h20 : ¬(LT A Y E X) := «lemma:trichotomy2» E X A Y h10
        exact h20 h19
      have h22 : EE E F A B := «lemma:trichotomy1» E F A B h17 h21 h15 h16
      have h23 : EE A B E F := «lemma:congruencesymmetric» E F A B h22
      have h24 : EE A Y E X := «cn:sumofparts» A B E F Y X h23 h14 h8 h4
      have h25 : LT E X E X := «lemma:lessthancongruence» E X A Y E X h10 h24
      have h26 : ¬(LT E X E X) := «lemma:trichotomy2» E X E X h25
      exact h26 h25
    exact Classical.byContradiction hf
  exact h27

end Euclid
