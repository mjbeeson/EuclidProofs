import EuclidAuto.Basic
import EuclidAuto.L_ETreflexive
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_parallelNC
import EuclidAuto.Prop37
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:41» (A B C D E : 𝕄) (h1 : PG A B C D) (h2 : CO A D E) :
    ET A B C E B C := by
  have h3 : PR A B C D := h1.1
  have h4 : NC A B C := («lemma:parallelNC» A B C D h3).1
  have h5 : TR A B C := h4
  have h22 : ET A B C E B C := by
    have hor : (A = E) ∨ (NE A E) := Classical.byCases (fun h : A = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h7 | h11
    · have h8 : ET A B C A B C := «lemma:ETreflexive» A B C h5
      have h9 : ET A B C E B C := by subst h7; exact h8
      exact h9
    · have h12 : PR A D B C := h1.2
      have h17 : PR B C E A := «lemma:collinearparallel» B C D A E (by bk) (by bk) (by bk)
      have h20 : ET A B C E B C := «proposition:37» A E B C (by bk)
      exact h20
  exact h22

end Euclid
