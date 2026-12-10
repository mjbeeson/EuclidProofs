import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:together» (A a B b C c D F G P Q : 𝕄) (h1 : TG A a B b C c) (h2 : EE D F A a) (h3 : EE F G B b) (h4 : BE D F G) (h5 : EE P Q C c) :
    (LT P Q D G) ∧ (NE A a) ∧ (NE B b) ∧ (NE C c) := by
  obtain ⟨R, h6⟩ := id h1
  have h7 : BE A a R := h6.1
  have h8 : EE a R B b := h6.2.1
  have h9 : LT C c A R := h6.2.2
  have h10 : EE B b a R := «lemma:congruencesymmetric» a R B b h8
  have h11 : EE F G a R := «lemma:congruencetransitive» F G B b a R h3 h10
  have h12 : EE D G A R := «cn:sumofparts» D F A a G R h2 h11 h4 h7
  have h13 : EE A R D G := «lemma:congruencesymmetric» D G A R h12
  have h14 : EE C c P Q := «lemma:congruencesymmetric» P Q C c h5
  have h15 : LT P Q A R := «lemma:lessthancongruence2» C c A R P Q h9 h14
  have h16 : LT P Q D G := «lemma:lessthancongruence» P Q A R D G h15 h13
  have h17 : NE A a := («lemma:betweennotequal» A a R h7).2.1
  have h18 : NE a R := («lemma:betweennotequal» A a R h7).1
  have h19 : NE B b := «axiom:nocollapse» a R B b h18 h8
  obtain ⟨S, h20⟩ := id h9
  have h21 : BE A S R := h20.1
  have h22 : EE A S C c := h20.2
  have h23 : NE A S := («lemma:betweennotequal» A S R h21).2.1
  have h24 : NE C c := «axiom:nocollapse» A S C c h23 h22
  have h25 : (LT P Q D G) ∧ (NE A a) ∧ (NE B b) ∧ (NE C c) := ⟨h16, h17, h19, h24⟩
  exact h25

end Euclid
