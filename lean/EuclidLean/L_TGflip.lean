import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TGflip» (A a B b C c : 𝕄) (h1 : TG A a B b C c) :
    (TG a A B b C c) ∧ (TG A a B b c C) := by
  obtain ⟨H, h2⟩ := id h1
  have h3 : BE A a H := h2.1
  have h4 : EE a H B b := h2.2.1
  have h5 : LT C c A H := h2.2.2
  have h6 : NE A a := («lemma:betweennotequal» A a H h3).2.1
  have h7 : NE a A := «lemma:inequalitysymmetric» A a h6
  have h8 : NE a H := («lemma:betweennotequal» A a H h3).1
  have h9 : NE B b := «axiom:nocollapse» a H B b h8 h4
  obtain ⟨h, h10⟩ := «lemma:extension» a A B b h7 h9
  have h11 : EE A a a A := «cn:equalityreverse» A a
  have h12 : EE a H B b := h2.2.1
  have h13 : EE A h B b := h10.2
  have h14 : EE B b A h := «lemma:congruencesymmetric» A h B b h13
  have h15 : EE a H A h := «lemma:congruencetransitive» a H B b A h h12 h14
  have h16 : BE A a H := h2.1
  have h17 : BE a A h := h10.1
  have h18 : EE A H a h := «cn:sumofparts» A a a A H h h11 h15 h16 h17
  have h19 : LT C c a h := «lemma:lessthancongruence» C c A H a h h5 h18
  have h20 : TG a A B b C c := ⟨h, h17, h13, h19⟩
  have h21 : EE C c c C := «cn:equalityreverse» C c
  have h22 : LT c C A H := «lemma:lessthancongruence2» C c A H c C h5 h21
  have h23 : TG A a B b c C := ⟨H, h16, h12, h22⟩
  have h24 : (TG a A B b C c) ∧ (TG A a B b c C) := ⟨h20, h23⟩
  exact h24

end Euclid
