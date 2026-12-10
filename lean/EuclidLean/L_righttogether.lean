import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_ray4
import EuclidLean.Prop14

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:righttogether» (G A B C : 𝕄) (h1 : RR G A B) (h2 : RR B A C) (h3 : OS G B A C) :
    (RT G A B B A C) ∧ (BE G A C) := by
  have h4 : RR B A G := «lemma:8.2» G A B h1
  obtain ⟨v1_X, h5'⟩ := id h4
  have h5 : NE A G := h5'.2.2.2
  have h6 : NE G A := «lemma:inequalitysymmetric» A G h5
  obtain ⟨D, h7⟩ := «lemma:extension» G A G A h6 h6
  have h8 : BE G A D := h7.1
  have h9 : B = B := «cn:equalityreflexive» B
  obtain ⟨v2_X, h10'⟩ := id h1
  have h10 : NE A B := h10'.2.2.2
  have h11 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h9)) h10
  have h12 : SU G A B B D := ⟨h11, h8⟩
  obtain ⟨v3_X, h13'⟩ := id h3
  have h13 : NC B A G := h13'.2.2
  have h14 : NC G A B := («lemma:NCorder» B A G h13).2.2.2.2
  have h15 : EA G A B G A B := «lemma:equalanglesreflexive» G A B h14
  have h16 : CO G A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h17 : NE A D := («lemma:betweennotequal» G A D h8).1
  have h18 : NE D A := «lemma:inequalitysymmetric» A D h17
  have h19 : RR D A B := «lemma:collinearright» G A B D h1 h16 h18
  have h20 : RR B A D := «lemma:8.2» D A B h19
  have h21 : EA B A C B A D := «lemma:Euclid4» B A C B A D h2 h20
  have h22 : RT G A B B A C := ⟨G, A, D, B, B, h12, h15, h21⟩
  have h23 : OS C B A G := «lemma:oppositesidesymmetric» G B A C h3
  have h24 : BE G A C := («proposition:14» G A B B C h22 h11 h23).2
  have h25 : (RT G A B B A C) ∧ (BE G A C) := ⟨h22, h24⟩
  exact h25

end Euclid
