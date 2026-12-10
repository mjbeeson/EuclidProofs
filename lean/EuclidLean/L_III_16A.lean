import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_8_7
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop05

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.16A» (J D P Q A B C : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A D B) (h5 : RR C A B) :
    ¬(ON C J) := by
  have h6 : NE A B := («lemma:betweennotequal» A D B h4).2.2
  have h7 : (BE A D B) ∨ (D = B) ∨ (BE A B D) := Or.inl h4
  have h8 : RA A B D := «lemma:ray4» A D B (Or.inl h4) h6
  have h9 : RR C A D := «lemma:8.3» C A B D h5 h8
  have h10 : RR D A C := «lemma:8.2» C A D h9
  have h11 : NC C A D := «lemma:rightangleNC» C A D h9
  have h12 : NC D A C := («lemma:NCorder» C A D h11).2.2.2.2
  have h13 : TR D A C := h12
  have h14 : ¬(RR D C A) := «lemma:8.7» C A D h9
  have h22 : ¬(ON C J) := by
    intro h15
    have h16 : EE D A D C := «lemma:radiiequal» J D P Q A C h1 h2 h15
    have h17 : IS D A C := ⟨h13, h16⟩
    have h18 : EA D A C D C A := «proposition:05» D A C h17
    have h19 : EA D C A D A C := «lemma:equalanglessymmetric» D A C D C A h18
    have h20 : RR D C A := «lemma:equaltorightisright» D A C D C A h10 h19
    have h21 : ¬(RR D C A) := h14
    exact h21 h20
  exact h22

end Euclid
