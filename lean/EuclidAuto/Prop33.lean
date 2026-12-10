import EuclidAuto.Basic
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.Prop04
import EuclidAuto.Prop27B
import EuclidAuto.Prop29B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:33» (A B C D M : 𝕄) (h1 : PR A B C D) (h2 : EE A B C D) (h3 : BE A M D) (h4 : BE B M C) :
    (PR A C B D) ∧ (EE A C B D) := by
  obtain ⟨a, b, c, d, m, h5⟩ := id h1
  have h9 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h16 : NC B C A := by
    have hf : (CO B C A) → False := by
      intro h11
      have h14 : CO C D C := Or.inr (Or.inl (show C = C by bk))
      have h15 : ME A B C D := ⟨C, (show NE A B by bk), (show NE C D by bk), (show CO A B C by bk), h14⟩
      exact (show ¬(ME A B C D) by bk) h15
    exact nc_of_not_co hf
  have h17 : OS A B C D := ⟨M, h3, (show CO B C M by bk), h16⟩
  have h18 : EA A B C B C D := «proposition:29B» A B C D h1 h17
  have h25 : NC B C D := by
    have hf : (CO B C D) → False := by
      intro h19
      have h22 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h23 : ME A B C D := ⟨B, (show NE A B by bk), (show NE C D by bk), h22, (show CO C D B by bk)⟩
      exact (show ¬(ME A B C D) by bk) h23
    exact nc_of_not_co hf
  have h27 : EA A B C D C B := «lemma:equalanglestransitive» A B C B C D D C B h18 (by bk)
  have h32 : (EE A C D B) ∧ (EA B A C C D B) ∧ (EA B C A C B D) := «proposition:04» B A C D C B (by bk) (by bk) h27
  have h37 : EA A C B C B D := «lemma:equalanglestransitive» A C B B C A C B D (by bk) (by bk)
  have h43 : OS A C B D := ⟨M, (show BE A M D by bk), (show CO C B M by bk), (show NC C B A by bk)⟩
  have h44 : PR A C B D := «proposition:27B» A C B D h37 h43
  exact (show (PR A C B D) ∧ (EE A C B D) by bk)

end Euclid
