import EuclidAuto.Basic
import EuclidAuto.L_collinearorder
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalitysymmetric
import EuclidAuto.L_extension
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ABCequalsCBA» (A B C : 𝕄) (h1 : NC A B C) :
    EA A B C C B A := by
  have h5 : NE B A := by
    intro h2
    have h3 : A = B := «lemma:equalitysymmetric» B A h2
    have h4 : CO A B C := Or.inl h3
    exact nc_co_false h1 h4
  have h9 : NE C B := by
    intro h6
    have h7 : CO C B A := Or.inl h6
    have h8 : CO A B C := («lemma:collinearorder» C B A h7).2.2.2.2
    exact nc_co_false h1 h8
  obtain ⟨E, h10⟩ := «lemma:extension» B A C B h5 h9
  have h14 : NE B C := by
    intro h11
    have h12 : CO A B C := Or.inr (Or.inr (Or.inl h11))
    have h13 : NC A B C := h1
    exact nc_co_false h13 h12
  have h15 : NE A B := «lemma:inequalitysymmetric» B A h5
  obtain ⟨F, h16⟩ := «lemma:extension» B C A B h14 h15
  have h17 : BE B C F := h16.1
  have h18 : EE C F A B := h16.2
  have h19 : EE B A F C := («lemma:doublereverse» C F A B h18).1
  have h20 : EE A E C B := h10.2
  have h21 : BE B A E := h10.1
  have h22 : BE F C B := «axiom:betweennesssymmetry» B C F h17
  have h23 : EE B E F B := «cn:sumofparts» B A F C E B h19 h20 h21 h22
  have h24 : EE F B B F := «cn:equalityreverse» F B
  have h25 : EE B E B F := «lemma:congruencetransitive» B E F B B F h23 h24
  have h26 : EE B F B E := «lemma:congruencesymmetric» B E B F h25
  have h27 : EE E F F E := «cn:equalityreverse» E F
  have h28 : RA B A E := «lemma:ray4» B E A (Or.inr (Or.inr (h21))) h5
  have h29 : RA B C F := «lemma:ray4» B F C (Or.inr (Or.inr (h17))) h14
  have h30 : EA A B C C B A := ⟨E, F, F, E, h28, h29, h29, h28, h25, h26, h27, h1⟩
  exact h30

end Euclid
