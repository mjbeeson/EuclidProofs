import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TGflip» (A a B b C c : 𝕄) (h1 : TG A a B b C c) :
    (TG a A B b C c) ∧ (TG A a B b c C) := by
  obtain ⟨H, h2⟩ := id h1
  have h9 : NE B b := «axiom:nocollapse» a H B b (by bk) (by bk)
  obtain ⟨h, h10⟩ := «lemma:extension» a A B b (by bk) h9
  have h11 : EE A a a A := «cn:equalityreverse» A a
  have h15 : EE a H A h := «lemma:congruencetransitive» a H B b A h (by bk) (by bk)
  have h18 : EE A H a h := «cn:sumofparts» A a a A H h h11 h15 (by bk) (by bk)
  have h19 : LT C c a h := «lemma:lessthancongruence» C c A H a h (by bk) h18
  have h20 : TG a A B b C c := ⟨h, (show BE a A h by bk), (show EE A h B b by bk), h19⟩
  have h21 : EE C c c C := «cn:equalityreverse» C c
  have h22 : LT c C A H := «lemma:lessthancongruence2» C c A H c C (by bk) h21
  have h23 : TG A a B b c C := ⟨H, (show BE A a H by bk), (show EE a H B b by bk), h22⟩
  exact (show (TG a A B b C c) ∧ (TG A a B b c C) by bk)

end Euclid
