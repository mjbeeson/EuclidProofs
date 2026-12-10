import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearparallel2» (A B C D E F : 𝕄) (h1 : PR A B C D) (h2 : CO C D E) (h3 : CO C D F) (h4 : NE E F) :
    PR A B E F := by
  have h5 : NE F E := «lemma:inequalitysymmetric» E F h4
  have h6 : NC A C D := («lemma:parallelNC» A B C D h1).2.1
  have h7 : NE C D := («lemma:NCdistinct» A C D h6).2.1
  have h8 : NE D C := «lemma:inequalitysymmetric» C D h7
  have h9 : CO D C E := («lemma:collinearorder» C D E h2).1
  have h10 : CO D C F := («lemma:collinearorder» C D F h3).1
  have h11 : CO C E F := «lemma:collinear4» D C E F h9 h10 h8
  have h41 : PR A B E F := by
    have hor : (E = D) ∨ (NE E D) := Classical.byCases (fun h : E = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h13 | h33
    · have h14 : NE D F := by subst h13; exact h4
      have h15 : NE F D := «lemma:inequalitysymmetric» D F h14
      have h16 : PR A B C D := h1
      have h17 : PR A B F D := «lemma:collinearparallel» A B C D F h16 h3 h15
      have h18 : PR A B D F := («lemma:parallelflip» A B F D h17).2.1
      have h19 : CO C F D := («lemma:collinearorder» D C F h10).2.1
      have h20 : CO C F E := («lemma:collinearorder» C E F h11).2.2.2.1
      have h29 : CO F D E := by
        have hor : (C = F) ∨ (NE C F) := Classical.byCases (fun h : C = F => Or.inl h) (fun h => Or.inr h)
        rcases hor with h22 | h26
        · have h23 : CO C D E := («lemma:collinearorder» D C E h9).1
          have h24 : CO F D E := by subst h22; exact h2
          exact h24
        · have h27 : CO F D E := «lemma:collinear4» C F D E h19 h20 h26
          exact h27
      have h30 : CO D F E := («lemma:collinearorder» F D E h29).1
      have h31 : PR A B E F := «lemma:collinearparallel» A B D F E h18 h30 h4
      exact h31
    · have h34 : PR A B C D := h1
      have h35 : PR A B E D := «lemma:collinearparallel» A B C D E h34 h2 h33
      have h36 : PR A B D E := («lemma:parallelflip» A B E D h35).2.1
      have h37 : CO D E F := «lemma:collinear4» C D E F h2 h3 h7
      have h38 : PR A B F E := «lemma:collinearparallel» A B D E F h36 h37 h5
      have h39 : PR A B E F := («lemma:parallelflip» A B F E h38).2.1
      exact h39
  exact h41

end Euclid
