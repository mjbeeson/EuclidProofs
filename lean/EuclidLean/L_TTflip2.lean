import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTflip2» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT A B C D H G F E := by
  obtain ⟨J, h2⟩ := id h1
  have h3 : BE E F J := h2.1
  have h4 : EE F J G H := h2.2.1
  have h5 : TG A B C D E J := h2.2.2
  obtain ⟨K, h6⟩ := id h5
  have h7 : BE A B K := h6.1
  have h8 : EE B K C D := h6.2.1
  have h9 : LT E J A K := h6.2.2
  have h10 : NE F J := («lemma:betweennotequal» E F J h3).1
  have h11 : NE G H := «axiom:nocollapse» F J G H h10 h4
  have h12 : NE H G := «lemma:inequalitysymmetric» G H h11
  have h13 : NE E F := («lemma:betweennotequal» E F J h3).2.1
  have h14 : NE F E := «lemma:inequalitysymmetric» E F h13
  obtain ⟨L, h15⟩ := «lemma:extension» H G F E h12 h14
  have h16 : BE H G L := h15.1
  have h17 : EE G L F E := h15.2
  have h18 : EE L G E F := («lemma:congruenceflip» G L F E h17).1
  have h19 : EE G H F J := «lemma:congruencesymmetric» F J G H h4
  have h20 : BE L G H := «axiom:betweennesssymmetry» H G L h16
  have h21 : EE L H E J := «cn:sumofparts» L G E F H J h18 h19 h20 h3
  have h22 : EE H L L H := «cn:equalityreverse» H L
  have h23 : EE H L E J := «lemma:congruencetransitive» H L L H E J h22 h21
  have h24 : EE E J H L := «lemma:congruencesymmetric» H L E J h23
  have h25 : LT H L A K := «lemma:lessthancongruence2» E J A K H L h9 h24
  have h26 : (BE A B K) ∧ (EE B K C D) ∧ (LT H L A K) := ⟨h7, h8, h25⟩
  have h27 : TG A B C D H L := ⟨K, h7, h8, h25⟩
  have h28 : (BE H G L) ∧ (EE G L F E) ∧ (TG A B C D H L) := ⟨h16, h17, h27⟩
  have h29 : TT A B C D H G F E := ⟨L, h16, h17, h27⟩
  exact h29

end Euclid
