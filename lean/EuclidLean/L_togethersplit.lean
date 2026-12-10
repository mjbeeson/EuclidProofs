import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_extension
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray3
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:togethersplit» (A B C D : 𝕄) (h1 : TG A B B C A C) (h2 : EE A B A D) (h3 : BE A D C) (h4 : NE A B) :
    LT D C B C := by
  have h5 : EE A D A B := «lemma:congruencesymmetric» A B A D h2
  have h6 : EE A B A B := «cn:congruencereflexive» A B
  have h7 : EE B C B C := «cn:congruencereflexive» B C
  have h8 : EE A C A C := «cn:congruencereflexive» A C
  have h9 : EE D C D C := «cn:congruencereflexive» D C
  have h10 : NE D C := («lemma:betweennotequal» A D C h3).1
  obtain ⟨X, h11⟩ := «lemma:extension» A B D C h4 h10
  have h12 : BE A B X := h11.1
  have h13 : EE B X D C := h11.2
  have h14 : EE A X A C := «cn:sumofparts» A B A D X C h2 h13 h12 h3
  obtain ⟨Y, h15⟩ := id h1
  have h16 : BE A B Y := h15.1
  have h17 : EE B Y B C := h15.2.1
  have h18 : LT A C A Y := h15.2.2
  have h19 : EE A C A X := «lemma:congruencesymmetric» A X A C h14
  have h20 : LT A X A Y := «lemma:lessthancongruence2» A C A Y A X h18 h19
  have h21 : RA A B X := «lemma:ray4» A X B (Or.inr (Or.inr (h12))) h4
  have h22 : RA A B Y := «lemma:ray4» A Y B (Or.inr (Or.inr (h16))) h4
  have h23 : RA A X Y := «lemma:ray3» A B X Y h21 h22
  have h24 : BE A X Y := «lemma:lessthanbetween» A X Y h20 h23
  have h25 : BE B X Y := «lemma:3.6a» A B X Y h12 h24
  have h26 : EE B X B X := «cn:congruencereflexive» B X
  have h27 : LT B X B Y := ⟨X, h25, h26⟩
  have h28 : LT D C B Y := «lemma:lessthancongruence2» B X B Y D C h27 h13
  have h29 : LT D C B C := «lemma:lessthancongruence» D C B Y B C h28 h17
  exact h29

end Euclid
