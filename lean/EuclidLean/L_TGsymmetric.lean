import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_doublereverse
import EuclidLean.L_extension
import EuclidLean.L_lessthancongruence

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TGsymmetric» (A a B b C c : 𝕄) (h1 : TG A a B b C c) :
    TG B b A a C c := by
  obtain ⟨H, h2⟩ := id h1
  have h3 : BE A a H := h2.1
  have h4 : EE a H B b := h2.2.1
  have h5 : LT C c A H := h2.2.2
  have h6 : NE a H := («lemma:betweennotequal» A a H h3).1
  have h7 : NE B b := «axiom:nocollapse» a H B b h6 h4
  have h8 : NE A a := («lemma:betweennotequal» A a H h3).2.1
  obtain ⟨F, h9⟩ := «lemma:extension» B b A a h7 h8
  have h10 : BE B b F := h9.1
  have h11 : EE b F A a := h9.2
  have h12 : EE a A F b := («lemma:doublereverse» b F A a h11).1
  have h13 : EE A a F b := («lemma:congruenceflip» a A F b h12).2.1
  have h14 : EE a H b B := («lemma:congruenceflip» a H B b h4).2.2
  have h15 : BE F b B := «axiom:betweennesssymmetry» B b F h10
  have h16 : EE A H F B := «cn:sumofparts» A a F b H B h13 h14 h3 h15
  have h17 : EE A H B F := («lemma:congruenceflip» A H F B h16).2.2
  have h18 : LT C c B F := «lemma:lessthancongruence» C c A H B F h5 h17
  have h19 : TG B b A a C c := ⟨F, h10, h11, h18⟩
  exact h19

end Euclid
