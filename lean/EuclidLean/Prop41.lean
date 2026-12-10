import EuclidLean.Basic
import EuclidLean.L_ETreflexive
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.Prop37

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
      have h13 : CO D A E := («lemma:collinearorder» A D E h2).1
      have h14 : PR B C A D := «lemma:parallelsymmetric» A D B C h12
      have h15 : PR B C D A := («lemma:parallelflip» B C A D h14).2.1
      have h16 : NE E A := «lemma:inequalitysymmetric» A E h11
      have h17 : PR B C E A := «lemma:collinearparallel» B C D A E h15 h13 h16
      have h18 : PR B C A E := («lemma:parallelflip» B C E A h17).2.1
      have h19 : PR A E B C := «lemma:parallelsymmetric» B C A E h18
      have h20 : ET A B C E B C := «proposition:37» A E B C h19
      exact h20
  exact h22

end Euclid
