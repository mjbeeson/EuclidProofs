import EuclidAuto.Basic
import EuclidAuto.L_ray3

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:equalangleshelper» (A B C a b c p q : 𝕄) (h1 : EA A B C a b c) (h2 : RA b a p) (h3 : RA b c q) :
    EA A B C p b q := by
  obtain ⟨U, V, u, v, h4⟩ := id h1
  have h5 : RA B A U := h4.1
  have h6 : RA B C V := h4.2.1
  have h7 : RA b a u := h4.2.2.1
  have h8 : RA b c v := h4.2.2.2.1
  have h9 : EE B U b u := h4.2.2.2.2.1
  have h10 : EE B V b v := h4.2.2.2.2.2.1
  have h11 : EE U V u v := h4.2.2.2.2.2.2.1
  have h12 : NC A B C := h4.2.2.2.2.2.2.2
  have h13 : RA b p u := «lemma:ray3» b a p u h2 h7
  have h14 : RA b q v := «lemma:ray3» b c q v h3 h8
  have h15 : EA A B C p b q := ⟨U, V, u, v, h5, h6, h13, h14, h9, h10, h11, h12⟩
  exact h15

end Euclid
