import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_NChelper
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:crossbar4» (A C a B b q : 𝕄) (h1 : NC A C a) (h2 : BE A B C) (h3 : BE a b C) (h4 : BE B q b) :
    ∃ X, (BE A X a) ∧ (BE C q X) := by
  have h10 : CO a C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h11 : CO a b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h15 : NC b C A := «lemma:NChelper» a C A b C (by bk) (by bk) h10 (by bk)
  obtain ⟨Y, h17⟩ := «postulate:Pasch-outer» b q B C A (by bk) (by bk) (by bk)
  obtain ⟨X, h22⟩ := «postulate:Pasch-outer» A Y b C a (by bk) (by bk) (by bk)
  have h26 : BE C q X := «lemma:3.6b» C q Y X (by bk) (by bk)
  exact ⟨X, (show (BE A X a) ∧ (BE C q X) by bk)⟩

end Euclid
