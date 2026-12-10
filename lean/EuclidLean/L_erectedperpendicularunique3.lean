import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_erectedperpendicularunique
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_rightangleNC
import EuclidLean.L_twosides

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
      have h10 : NE A B := («lemma:NCdistinct» A B E h9).1
      have h11 : (SS C E A B) ∨ (OS C A B E) := «lemma:twosides» A B C E h10 h7 h8 h9
      have h44 : CO B C E := by
        rcases h11 with h13 | h17
        · have h14 : RA B C E := «lemma:erectedperpendicularunique» A B C E h1 h2 h13
          have h15 : CO B C E := «lemma:rayimpliescollinear» B C E h14
          exact h15
        · have h18 : NE B C := («lemma:NCdistinct» A B C h8).2.1
          have h19 : NE C B := «lemma:inequalitysymmetric» B C h18
          obtain ⟨K, h20⟩ := «lemma:extension» C B C B h19 h19
          have h21 : BE C B K := h20.1
          have h22 : NE B K := («lemma:betweennotequal» C B K h21).1
          have h23 : NE K B := «lemma:inequalitysymmetric» B K h22
          have h24 : CO C B K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))
          have h25 : RR C B A := «lemma:8.2» A B C h1
          have h26 : RR K B A := «lemma:collinearright» C B A K h25 h24 h23
          have h27 : RR A B K := «lemma:8.2» K B A h26
          have h28 : NC A B K := «lemma:rightangleNC» A B K h27
          have h29 : BE K B C := «axiom:betweennesssymmetry» C B K h21
          have h30 : B = B := «cn:equalityreflexive» B
          have h31 : CO A B B := Or.inr (Or.inr (Or.inl h30))
          have h32 : OS E A B C := «lemma:oppositesidesymmetric» C A B E h17
          obtain ⟨V, h33⟩ := id h32
          have h34 : BE E V C := h33.1
          have h35 : CO A B V := h33.2.1
          have h36 : SS K E A B := ⟨C, B, V, h31, h35, h29, h34, h28, h9⟩
          have h37 : RA B K E := «lemma:erectedperpendicularunique» A B K E h27 h2 h36
          have h38 : CO B K E := «lemma:rayimpliescollinear» B K E h37
          have h39 : CO B K C := («lemma:collinearorder» C B K h24).2.1
          have h40 : CO B K B := Or.inr (Or.inl h30)
          have h41 : CO C E B := «lemma:collinear5» B K C E B h22 h39 h38 h40
          have h42 : CO B C E := («lemma:collinearorder» C E B h41).2.2.1
          exact h42
      exact h44
  exact h46

end Euclid
