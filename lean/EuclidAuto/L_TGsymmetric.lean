import EuclidAuto.Basic
import EuclidAuto.L_doublereverse
import EuclidAuto.L_extension
import EuclidAuto.L_lessthancongruence
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TGsymmetric» (A a B b C c : 𝕄) (h1 : TG A a B b C c) :
    TG B b A a C c := by
  obtain ⟨H, h2⟩ := id h1
  have h7 : NE B b := «axiom:nocollapse» a H B b (by bk) (by bk)
  obtain ⟨F, h9⟩ := «lemma:extension» B b A a h7 (by bk)
  have h12 : EE a A F b := («lemma:doublereverse» b F A a (by bk)).1
  have h16 : EE A H F B := «cn:sumofparts» A a F b H B (by bk) (by bk) (by bk) (by bk)
  have h18 : LT C c B F := «lemma:lessthancongruence» C c A H B F (by bk) (by bk)
  have h19 : TG B b A a C c := ⟨F, (show BE B b F by bk), (show EE b F A a by bk), h18⟩
  exact h19

end Euclid
