import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:together» (A a B b C c D F G P Q : 𝕄) (h1 : TG A a B b C c) (h2 : EE D F A a) (h3 : EE F G B b) (h4 : BE D F G) (h5 : EE P Q C c) :
    (LT P Q D G) ∧ (NE A a) ∧ (NE B b) ∧ (NE C c) := by
  obtain ⟨R, h6⟩ := id h1
  have h11 : EE F G a R := «lemma:congruencetransitive» F G B b a R h3 (by bk)
  have h12 : EE D G A R := «cn:sumofparts» D F A a G R h2 h11 h4 (by bk)
  have h15 : LT P Q A R := «lemma:lessthancongruence2» C c A R P Q (by bk) (by bk)
  have h16 : LT P Q D G := «lemma:lessthancongruence» P Q A R D G h15 (by bk)
  have h19 : NE B b := «axiom:nocollapse» a R B b (by bk) (by bk)
  obtain ⟨S, h20⟩ := (show LT C c A R by bk)
  have h24 : NE C c := «axiom:nocollapse» A S C c (by bk) (by bk)
  exact (show (LT P Q D G) ∧ (NE A a) ∧ (NE B b) ∧ (NE C c) by bk)

end Euclid
