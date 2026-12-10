import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_parallelNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearparallel2» (A B C D E F : 𝕄) (h1 : PR A B C D) (h2 : CO C D E) (h3 : CO C D F) (h4 : NE E F) :
    PR A B E F := by
  have h6 : NC A C D := («lemma:parallelNC» A B C D h1).2.1
  have h11 : CO C E F := «lemma:collinear4» D C E F (by bk) (by bk) (by bk)
  have h41 : PR A B E F := by
    have hor : (E = D) ∨ (NE E D) := Classical.byCases (fun h : E = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h13 | h33
    · have h14 : NE D F := by subst h13; exact h4
      have h17 : PR A B F D := «lemma:collinearparallel» A B C D F (by bk) h3 (by bk)
      have h29 : CO F D E := by
        have hor : (C = F) ∨ (NE C F) := Classical.byCases (fun h : C = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h22 | h26
        · have h24 : CO F D E := by subst h22; exact h2
          exact h24
        · have h27 : CO F D E := «lemma:collinear4» C F D E (by bk) (by bk) h26
          exact h27
      have h31 : PR A B E F := «lemma:collinearparallel» A B D F E (by bk) (by bk) h4
      exact h31
    · have h35 : PR A B E D := «lemma:collinearparallel» A B C D E (by bk) h2 h33
      have h37 : CO D E F := «lemma:collinear4» C D E F h2 h3 (by bk)
      have h38 : PR A B F E := «lemma:collinearparallel» A B D E F (by bk) h37 (by bk)
      exact (show PR A B E F by bk)
  exact h41

end Euclid
