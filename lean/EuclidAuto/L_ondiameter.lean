import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_lessthancongruence
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ondiameter» (K F P Q D M N : 𝕄) (h1 : CI K F P Q) (h2 : EE F D P Q) (h3 : EE F M P Q) (h4 : BE D F M) (h5 : BE D N M) :
    IC N K := by
  have h17 : (BE D N F) ∨ (BE F N M) ∨ (F = N) := by
    have hf : (¬((BE D N F) ∨ (BE F N M) ∨ (F = N))) → False := by
      intro h8
      have h9 : (¬(BE D N F)) ∧ (¬(BE F N M)) ∧ (NE F N) := ⟨fun h => h8 (Or.inl h), fun h => h8 (Or.inr (Or.inl h)), fun h => h8 (Or.inr (Or.inr (h)))⟩
      have h15 : ¬(BE D F N) := by
        intro h13
        have h14 : BE F N M := «lemma:3.6a» D F N M h13 h5
        exact (show ¬(BE F N M) by bk) h14
      have h16 : F = N := «axiom:connectivity» D F M N h4 h5 h15 (by bk)
      exact (show NE F N by bk) h16
    exact Classical.byContradiction hf
  have h37 : IC N K := by
    rcases h17 with h20 | h27 | h33
    · have h23 : LT F N F D := ⟨N, (show BE F N D by bk), (show EE F N F N by bk)⟩
      have h24 : LT F N P Q := «lemma:lessthancongruence» F N F D P Q h23 h2
      have h25 : IC N K := ⟨F, P, Q, h1, Or.inr (h24)⟩
      exact h25
    · have h29 : LT F N F M := ⟨N, h27, (show EE F N F N by bk)⟩
      have h30 : LT F N P Q := «lemma:lessthancongruence» F N F M P Q h29 h3
      have h31 : IC N K := ⟨F, P, Q, h1, Or.inr (h30)⟩
      exact h31
    · have h35 : IC N K := ⟨F, P, Q, h1, Or.inl (show N = F by bk)⟩
      exact h35
  exact h37

end Euclid
