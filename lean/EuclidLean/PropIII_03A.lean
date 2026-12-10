import EuclidLean.Basic
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.03A» (J E A C D B F : 𝕄) (h1 : CI J E E A) (h2 : ON C J) (h3 : ON D J) (h4 : ON A J) (h5 : ON B J) (h6 : MI A F B) (h7 : NC A B E) :
    (RR A F E) ∧ (RR B F E) := by
  have h8 : EE E A E B := «lemma:radiiequal» J E E A A B h1 h4 h5
  have h9 : EE A F F B := h6.2
  have h10 : BE A F B := h6.1
  have h11 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h12 : CO A B F := («lemma:collinearorder» A F B h11).2.2.2.1
  have h13 : EE A F B F := («lemma:congruenceflip» A F F B h9).2.2
  have h16 : NE E F := by
    intro h14
    have h15 : NC A B F := by subst h14; exact h7
    exact nc_co_false h15 h12
  have h17 : NE F E := «lemma:inequalitysymmetric» E F h16
  have h18 : EE A E B E := («lemma:congruenceflip» E A E B h8).1
  have h19 : RR A F E := ⟨B, h10, h13, h18, h17⟩
  have h20 : EE B F A F := «lemma:congruencesymmetric» A F B F h13
  have h21 : EE B E A E := «lemma:congruencesymmetric» A E B E h18
  have h22 : BE B F A := «axiom:betweennesssymmetry» A F B h10
  have h23 : RR B F E := ⟨A, h22, h20, h21, h17⟩
  have h24 : (RR A F E) ∧ (RR B F E) := ⟨h19, h23⟩
  exact h24

end Euclid
