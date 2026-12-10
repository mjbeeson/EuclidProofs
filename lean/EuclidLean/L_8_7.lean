import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_droppedperpendicularunique
import EuclidLean.L_extension
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:8.7» (C B A : 𝕄) (h1 : RR C B A) :
    ¬(RR A C B) := by
  have h2 : RR A B C := «lemma:8.2» C B A h1
  obtain ⟨v1_X, h3'⟩ := id h2
  have h3 : NE B C := h3'.2.2.2
  have h4 : NE C B := «lemma:inequalitysymmetric» B C h3
  obtain ⟨E, h5⟩ := «lemma:extension» B C C B h3 h4
  have h6 : BE B C E := h5.1
  have h7 : EE C E C B := h5.2
  have h8 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h9 : CO E C B := («lemma:collinearorder» B C E h8).2.2.2.2
  have h10 : RR A B C := «lemma:8.2» C B A h1
  have h11 : RA B C E := «lemma:ray4» B E C (Or.inr (Or.inr (h6))) h3
  have h12 : RR A B E := «lemma:8.3» A B C E h10 h11
  have h13 : RR E B A := «lemma:8.2» A B E h12
  have h35 : ¬(RR A C B) := by
    intro h14
    have h15 : RR B C A := «lemma:8.2» A C B h14
    obtain ⟨F, h16⟩ := id h15
    have h17 : BE B C F := h16.1
    have h18 : EE B C F C := h16.2.1
    have h19 : EE B A F A := h16.2.2.1
    have h20 : NE C A := h16.2.2.2
    have h21 : EE F C B C := «lemma:congruencesymmetric» B C F C h18
    have h22 : EE C F B C := («lemma:congruenceflip» F C B C h21).2.1
    have h23 : EE C E B C := («lemma:congruenceflip» C E C B h7).2.2
    have h24 : EE B C C E := «lemma:congruencesymmetric» C E B C h23
    have h25 : EE C F C E := «lemma:congruencetransitive» C F B C C E h22 h24
    have h26 : F = E := «lemma:extensionunique» B C F E h17 h6 h25
    have h27 : BE E C B := «axiom:betweennesssymmetry» B C E h6
    have h28 : EE F A B A := «lemma:congruencesymmetric» B A F A h19
    have h29 : EE E A B A := by subst h26; exact h28
    have h30 : EE E C B C := («lemma:congruenceflip» C E C B h7).1
    have h31 : (BE E C B) ∧ (EE E C B C) ∧ (EE E A B A) ∧ (NE C A) := ⟨h27, h30, h29, h20⟩
    have h32 : RR E C A := ⟨B, h27, h30, h29, h20⟩
    have h33 : RR E B A := h13
    have h34 : C = B := «lemma:droppedperpendicularunique» E C A B h32 h33 h9
    exact h4 h34
  exact h35

end Euclid
