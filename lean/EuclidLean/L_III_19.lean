import EuclidLean.Basic
import EuclidLean.L_III_18
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_erectedperpendicularunique3

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.19» (J F P Q D E C A : 𝕄) (h1 : CI J F P Q) (h2 : TA D E J C) (h3 : PA A C D E C) :
    CO F A C := by
  have h4 : PA F C D E C := «lemma:III.18» J F P Q D E C h1 h2
  obtain ⟨H, R, S, X, h5⟩ := id h2
  have h6 : BE D C X := h5.2.2.1
  have h7 : NE D E := h5.2.2.2.2.2
  have h8 : NE D C := («lemma:betweennotequal» D C X h6).2.1
  obtain ⟨U, h9⟩ := id h4
  have h10 : CO D E C := h9.2.1
  have h11 : CO D E U := h9.2.2.1
  have h12 : RR U C F := h9.2.2.2
  obtain ⟨V, h13⟩ := id h3
  have h14 : CO D E V := h13.2.2.1
  have h15 : RR V C A := h13.2.2.2
  have h16 : D = D := «cn:equalityreflexive» D
  have h17 : CO D E D := Or.inr (Or.inl h16)
  have h18 : CO U C D := «lemma:collinear5» D E U C D h7 h11 h10 h17
  have h19 : CO V C D := «lemma:collinear5» D E V C D h7 h14 h10 h17
  have h20 : RR D C F := «lemma:collinearright» U C F D h12 h18 h8
  have h21 : RR D C A := «lemma:collinearright» V C A D h15 h19 h8
  have h22 : CO C F A := «lemma:erectedperpendicularunique3» D C F A h20 h21
  have h23 : CO F A C := («lemma:collinearorder» C F A h22).2.1
  exact h23

end Euclid
