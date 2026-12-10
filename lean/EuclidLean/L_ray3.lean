import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_outerconnectivity

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:ray3» (B C D V : 𝕄) (h1 : RA B C D) (h2 : RA B C V) :
    RA B D V := by
  obtain ⟨E, h3⟩ := id h1
  obtain ⟨H, h4⟩ := id h2
  have h5 : BE E B C := h3.2
  have h6 : BE E B D := h3.1
  have h7 : BE H B V := h4.1
  have h8 : BE H B C := h4.2
  have h22 : BE E B V := by
    have hf : (¬(BE E B V)) → False := by
      intro h9
      have h13 : ¬(BE B E H) := by
        intro h10
        have h11 : BE H E B := «axiom:betweennesssymmetry» B E H h10
        have h12 : BE E B V := «lemma:3.6a» H E B V h11 h7
        exact h9 h12
      have h17 : ¬(BE B H E) := by
        intro h14
        have h15 : BE E H B := «axiom:betweennesssymmetry» B H E h14
        have h16 : BE E B V := «lemma:3.7a» E H B V h15 h7
        exact h9 h16
      have h18 : BE C B E := «axiom:betweennesssymmetry» E B C h5
      have h19 : BE C B H := «axiom:betweennesssymmetry» H B C h8
      have h20 : H = E := «lemma:outerconnectivity» C B H E h19 h18 h17 h13
      have h21 : BE E B V := by subst h20; exact h7
      exact h9 h21
    exact Classical.byContradiction hf
  have h23 : RA B D V := ⟨E, h22, h6⟩
  exact h23

end Euclid
