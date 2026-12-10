import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_erectedperpendicularunique
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_twosides
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:erectedperpendicularunique3» (A B C E : 𝕄) (h1 : RR A B C) (h2 : RR A B E) :
    CO B C E := by
  have h46 : CO B C E := by
    have hor : (C = E) ∨ (NE C E) := Classical.byCases (fun h : C = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h4 | h7
    · have h5 : CO B C E := Or.inr (Or.inr (Or.inl h4))
      exact h5
    · have h8 : NC A B C := «lemma:rightangleNC» A B C h1
      have h9 : NC A B E := «lemma:rightangleNC» A B E h2
      have h11 : (SS C E A B) ∨ (OS C A B E) := «lemma:twosides» A B C E (by bk) h7 h8 h9
      have h44 : CO B C E := by
        rcases h11 with h13 | h17
        · have h14 : RA B C E := «lemma:erectedperpendicularunique» A B C E h1 h2 h13
          have h15 : CO B C E := «lemma:rayimpliescollinear» B C E h14
          exact h15
        · obtain ⟨K, h20⟩ := «lemma:extension» C B C B (by bk) (by bk)
          have h24 : CO C B K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B K by bk)))))
          have h25 : RR C B A := «lemma:8.2» A B C h1
          have h26 : RR K B A := «lemma:collinearright» C B A K h25 h24 (by bk)
          have h27 : RR A B K := «lemma:8.2» K B A h26
          have h28 : NC A B K := «lemma:rightangleNC» A B K h27
          have h31 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
          have h32 : OS E A B C := «lemma:oppositesidesymmetric» C A B E h17
          obtain ⟨V, h33⟩ := id h32
          have h36 : SS K E A B := ⟨C, B, V, h31, (show CO A B V by bk), (show BE K B C by bk), (show BE E V C by bk), h28, h9⟩
          have h37 : RA B K E := «lemma:erectedperpendicularunique» A B K E h27 h2 h36
          have h38 : CO B K E := «lemma:rayimpliescollinear» B K E h37
          have h40 : CO B K B := Or.inr (Or.inl (show B = B by bk))
          have h41 : CO C E B := «lemma:collinear5» B K C E B (by bk) (by bk) h38 h40
          exact (show CO B C E by bk)
      exact h44
  exact h46

end Euclid
