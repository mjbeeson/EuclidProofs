import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossbar4» (A C a B b q : 𝕄) (h1 : NC A C a) (h2 : BE A B C) (h3 : BE a b C) (h4 : BE B q b) :
    ∃ X, (BE A X a) ∧ (BE C q X) := by
  have h5 : BE b q B := «axiom:betweennesssymmetry» B q b h4
  have h6 : BE C B A := «axiom:betweennesssymmetry» A B C h2
  have h7 : BE C b a := «axiom:betweennesssymmetry» a b C h3
  have h8 : NC a C A := («lemma:NCorder» A C a h1).2.2.2.2
  have h9 : C = C := «cn:equalityreflexive» C
  have h10 : CO a C C := Or.inr (Or.inr (Or.inl h9))
  have h11 : CO a b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h12 : CO a C b := («lemma:collinearorder» a b C h11).2.2.2.1
  have h13 : NE C b := («lemma:betweennotequal» C b a h7).2.1
  have h14 : NE b C := «lemma:inequalitysymmetric» C b h13
  have h15 : NC b C A := «lemma:NChelper» a C A b C h8 h12 h10 h14
  have h16 : NC C A b := («lemma:NCorder» b C A h15).2.1
  obtain ⟨Y, h17⟩ := «postulate:Pasch-outer» b q B C A h5 h6 h16
  have h18 : BE C q Y := h17.2
  have h19 : BE b Y A := h17.1
  have h20 : NC C a A := («lemma:NCorder» a C A h8).1
  have h21 : BE A Y b := «axiom:betweennesssymmetry» b Y A h19
  obtain ⟨X, h22⟩ := «postulate:Pasch-outer» A Y b C a h21 h7 h20
  have h23 : BE C Y X := h22.2
  have h24 : BE A X a := h22.1
  have h25 : BE C q Y := h17.2
  have h26 : BE C q X := «lemma:3.6b» C q Y X h25 h23
  have h27 : (BE A X a) ∧ (BE C q X) := ⟨h24, h26⟩
  exact ⟨X, h27⟩

end Euclid
