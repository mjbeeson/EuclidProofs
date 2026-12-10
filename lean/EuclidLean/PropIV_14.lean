import EuclidLean.Basic
import EuclidLean.L_IV_13A
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.14» (A B C D E : 𝕄) (h1 : EE A B B C) (h2 : EE B C C D) (h3 : EE C D D E) (h4 : EE D E E A) (h5 : EA E A B A B C) (h6 : EA A B C B C D) (h7 : EA B C D C D E) (h8 : EA C D E D E A) (h9 : SS A D B C) (h10 : SS E B D C) :
    ∃ J X, (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) := by
  obtain ⟨X, h11⟩ := «lemma:IV.13A» A B C D E h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h12 : NE X B := h11.1
  have h13 : EE X B X A := h11.2.1
  have h14 : EE X B X C := h11.2.2.1
  have h15 : EE X B X D := h11.2.2.2.1
  have h16 : EE X B X E := h11.2.2.2.2
  have h17 : NE X A := «axiom:nocollapse» X B X A h12 h13
  obtain ⟨J, h18⟩ := «postulate:Euclid3» X A h17
  have h19 : ON B J := ⟨X, A, X, h18, h13, h17⟩
  have h20 : EE X C X B := «lemma:congruencesymmetric» X B X C h14
  have h21 : EE X C X A := «lemma:congruencetransitive» X C X B X A h20 h13
  have h22 : ON C J := ⟨X, A, X, h18, h21, h17⟩
  have h23 : EE X D X B := «lemma:congruencesymmetric» X B X D h15
  have h24 : EE X D X A := «lemma:congruencetransitive» X D X B X A h23 h13
  have h25 : ON D J := ⟨X, A, X, h18, h24, h17⟩
  have h26 : EE X E X B := «lemma:congruencesymmetric» X B X E h16
  have h27 : EE X E X A := «lemma:congruencetransitive» X E X B X A h26 h13
  have h28 : ON E J := ⟨X, A, X, h18, h27, h17⟩
  have h29 : (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) := ⟨h18, h19, h22, h25, h28⟩
  exact ⟨J, X, h29⟩

end Euclid
