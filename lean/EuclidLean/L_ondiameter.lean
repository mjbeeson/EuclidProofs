import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_betweennotequal
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ondiameter» (K F P Q D M N : 𝕄) (h1 : CI K F P Q) (h2 : EE F D P Q) (h3 : EE F M P Q) (h4 : BE D F M) (h5 : BE D N M) :
    IC N K := by
  have h6 : NE D F := («lemma:betweennotequal» D F M h4).2.1
  have h7 : NE F D := «lemma:inequalitysymmetric» D F h6
  have h17 : (BE D N F) ∨ (BE F N M) ∨ (F = N) := by
    have hf : (¬((BE D N F) ∨ (BE F N M) ∨ (F = N))) → False := by
      intro h8
      have h9 : (¬(BE D N F)) ∧ (¬(BE F N M)) ∧ (NE F N) := ⟨fun h => h8 (Or.inl h), fun h => h8 (Or.inr (Or.inl h)), fun h => h8 (Or.inr (Or.inr (h)))⟩
      have h10 : ¬(BE D N F) := h9.1
      have h11 : ¬(BE F N M) := h9.2.1
      have h12 : NE F N := h9.2.2
      have h15 : ¬(BE D F N) := by
        intro h13
        have h14 : BE F N M := «lemma:3.6a» D F N M h13 h5
        exact h11 h14
      have h16 : F = N := «axiom:connectivity» D F M N h4 h5 h15 h10
      exact h12 h16
    exact Classical.byContradiction hf
  have h18 : EE F N F N := «cn:congruencereflexive» F N
  have h37 : IC N K := by
    rcases h17 with h20 | h27 | h33
    · have h21 : BE F N D := «axiom:betweennesssymmetry» D N F h20
      have h22 : (BE F N D) ∧ (EE F D P Q) ∧ (EE F N F N) := ⟨h21, h2, h18⟩
      have h23 : LT F N F D := ⟨N, h21, h18⟩
      have h24 : LT F N P Q := «lemma:lessthancongruence» F N F D P Q h23 h2
      have h25 : IC N K := ⟨F, P, Q, h1, Or.inr (h24)⟩
      exact h25
    · have h28 : (BE F N M) ∧ (EE F M P Q) ∧ (EE F N F N) := ⟨h27, h3, h18⟩
      have h29 : LT F N F M := ⟨N, h27, h18⟩
      have h30 : LT F N P Q := «lemma:lessthancongruence» F N F M P Q h29 h3
      have h31 : IC N K := ⟨F, P, Q, h1, Or.inr (h30)⟩
      exact h31
    · have h34 : N = F := «lemma:equalitysymmetric» F N h33
      have h35 : IC N K := ⟨F, P, Q, h1, Or.inl h34⟩
      exact h35
  exact h37

end Euclid
