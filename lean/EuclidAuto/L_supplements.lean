import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplements» (A B C a b c D F d f : 𝕄) (h1 : EA A B C a b c) (h2 : SU A B C D F) (h3 : SU a b c d f) :
    EA D B F d b f := by
  have h4 : BE A B F := h2.2
  have h5 : RA B C D := h2.1
  have h6 : BE a b f := h3.2
  have h7 : RA b c d := h3.1
  obtain ⟨U, V, u, v, h9⟩ := (show EA A B C a b c by bk)
  have h15 : NE B U := «lemma:raystrict» B A U (by bk)
  have h17 : NE b u := «lemma:raystrict» b a u (by bk)
  obtain ⟨W, h19⟩ := «lemma:extension» U B U B (by bk) (by bk)
  obtain ⟨w, h22⟩ := «lemma:extension» u b U B (by bk) (by bk)
  have h27 : EE B W b w := «lemma:congruencetransitive» B W U B b w (by bk) (by bk)
  have h33 : EE V W v w := «axiom:5-line» B W b w U V u v h27 (by bk) (by bk) (by bk) (by bk) (by bk)
  have h37 : (BE B U A) ∨ (A = U) ∨ (BE B A U) := «lemma:ray1» B A U (by bk)
  have h52 : BE A B W := by
    rcases h37 with h39 | h44 | h47
    · have h42 : BE A B W := «lemma:3.7a» A U B W (by bk) (by bk)
      exact h42
    · have h45 : BE A B W := by have hr := (show BE U B W by bk); subst h44; exact hr
      exact h45
    · have h50 : BE A B W := «lemma:3.6a» U A B W (by bk) (by bk)
      exact h50
  have h53 : RA B F W := ⟨A, h52, (show BE A B F by bk)⟩
  have h54 : (BE B W F) ∨ (F = W) ∨ (BE B F W) := «lemma:ray1» B F W h53
  have h65 : BE U B F := by
    rcases h54 with h56 | h59 | h62
    · have h57 : BE U B F := «lemma:3.7b» U B W F (by bk) h56
      exact h57
    · have h60 : BE U B F := by have hr := (show BE U B W by bk); subst h59; exact hr
      exact h60
    · have h63 : BE U B F := «axiom:innertransitivity» U B W F (by bk) h62
      exact h63
  have h66 : (BE b u a) ∨ (a = u) ∨ (BE b a u) := «lemma:ray1» b a u (by bk)
  have h81 : BE a b w := by
    rcases h66 with h68 | h73 | h76
    · have h71 : BE a b w := «lemma:3.7a» a u b w (by bk) (by bk)
      exact h71
    · have h74 : BE a b w := by have hr := (show BE u b w by bk); subst h73; exact hr
      exact h74
    · have h79 : BE a b w := «lemma:3.6a» u a b w (by bk) (by bk)
      exact h79
  have h82 : RA b f w := ⟨a, h81, (show BE a b f by bk)⟩
  have h97 : NC D B F := by
    have hf : (CO D B F) → False := by
      intro h83
      have h84 : CO B C D := «lemma:rayimpliescollinear» B C D h5
      have h86 : NE B D := «lemma:raystrict» B C D h5
      have h88 : CO B F C := «lemma:collinear4» D B F C h83 (by bk) (by bk)
      have h89 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B F by bk)))))
      have h94 : CO B A C := «lemma:collinear4» F B A C (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
    exact nc_of_not_co hf
  have h98 : RA B D V := «lemma:ray3» B C D V h5 (by bk)
  have h100 : RA b d v := «lemma:ray3» b c d v h7 (by bk)
  have h105 : EA D B F d b f := ⟨V, W, v, w, h98, (show RA B F W by bk), h100, (show RA b f w by bk), (show EE B V b v by bk), (show EE B W b w by bk), (show EE V W v w by bk), h97⟩
  exact h105

end Euclid
