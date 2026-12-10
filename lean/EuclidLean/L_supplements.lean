import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:supplements» (A B C a b c D F d f : 𝕄) (h1 : EA A B C a b c) (h2 : SU A B C D F) (h3 : SU a b c d f) :
    EA D B F d b f := by
  have h4 : BE A B F := h2.2
  have h5 : RA B C D := h2.1
  have h6 : BE a b f := h3.2
  have h7 : RA b c d := h3.1
  have h8 : EA A B C a b c := h1
  obtain ⟨U, V, u, v, h9⟩ := id h8
  have h10 : RA B A U := h9.1
  have h11 : RA B C V := h9.2.1
  have h12 : RA b a u := h9.2.2.1
  have h13 : RA b c v := h9.2.2.2.1
  have h14 : EE B U b u := h9.2.2.2.2.1
  have h15 : NE B U := «lemma:raystrict» B A U h10
  have h16 : NE U B := «lemma:inequalitysymmetric» B U h15
  have h17 : NE b u := «lemma:raystrict» b a u h12
  have h18 : NE u b := «lemma:inequalitysymmetric» b u h17
  obtain ⟨W, h19⟩ := «lemma:extension» U B U B h16 h16
  have h20 : BE U B W := h19.1
  have h21 : BE a b f := h6
  obtain ⟨w, h22⟩ := «lemma:extension» u b U B h18 h16
  have h23 : BE u b w := h22.1
  have h24 : EE b w U B := h22.2
  have h25 : EE B W U B := h19.2
  have h26 : EE U B b w := «lemma:congruencesymmetric» b w U B h24
  have h27 : EE B W b w := «lemma:congruencetransitive» B W U B b w h25 h26
  have h28 : EE U B u b := («lemma:congruenceflip» B U b u h14).1
  have h29 : EE U V u v := h9.2.2.2.2.2.2.1
  have h30 : EE B V b v := h9.2.2.2.2.2.1
  have h31 : BE U B W := h19.1
  have h32 : BE u b w := h22.1
  have h33 : EE V W v w := «axiom:5-line» B W b w U V u v h27 h29 h30 h31 h32 h28
  have h34 : BE U B W := h19.1
  have h35 : BE A B F := h4
  have h36 : RA B A U := h9.1
  have h37 : (BE B U A) ∨ (A = U) ∨ (BE B A U) := «lemma:ray1» B A U h36
  have h52 : BE A B W := by
    rcases h37 with h39 | h44 | h47
    · have h40 : BE A U B := «axiom:betweennesssymmetry» B U A h39
      have h41 : BE U B W := h19.1
      have h42 : BE A B W := «lemma:3.7a» A U B W h40 h41
      exact h42
    · have h45 : BE A B W := by subst h44; exact h20
      exact h45
    · have h48 : BE U A B := «axiom:betweennesssymmetry» B A U h47
      have h49 : BE U B W := h19.1
      have h50 : BE A B W := «lemma:3.6a» U A B W h48 h49
      exact h50
  have h53 : RA B F W := ⟨A, h52, h35⟩
  have h54 : (BE B W F) ∨ (F = W) ∨ (BE B F W) := «lemma:ray1» B F W h53
  have h65 : BE U B F := by
    rcases h54 with h56 | h59 | h62
    · have h57 : BE U B F := «lemma:3.7b» U B W F h34 h56
      exact h57
    · have h60 : BE U B F := by subst h59; exact h20
      exact h60
    · have h63 : BE U B F := «axiom:innertransitivity» U B W F h34 h62
      exact h63
  have h66 : (BE b u a) ∨ (a = u) ∨ (BE b a u) := «lemma:ray1» b a u h12
  have h81 : BE a b w := by
    rcases h66 with h68 | h73 | h76
    · have h69 : BE a u b := «axiom:betweennesssymmetry» b u a h68
      have h70 : BE u b w := h22.1
      have h71 : BE a b w := «lemma:3.7a» a u b w h69 h70
      exact h71
    · have h74 : BE a b w := by subst h73; exact h23
      exact h74
    · have h77 : BE u a b := «axiom:betweennesssymmetry» b a u h76
      have h78 : BE u b w := h22.1
      have h79 : BE a b w := «lemma:3.6a» u a b w h77 h78
      exact h79
  have h82 : RA b f w := ⟨a, h81, h21⟩
  have h97 : NC D B F := by
    have hf : (CO D B F) → False := by
      intro h83
      have h84 : CO B C D := «lemma:rayimpliescollinear» B C D h5
      have h85 : CO D B C := («lemma:collinearorder» B C D h84).2.2.1
      have h86 : NE B D := «lemma:raystrict» B C D h5
      have h87 : NE D B := «lemma:inequalitysymmetric» B D h86
      have h88 : CO B F C := «lemma:collinear4» D B F C h83 h85 h87
      have h89 : CO A B F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
      have h90 : CO F B A := («lemma:collinearorder» A B F h89).2.2.2.2
      have h91 : CO F B C := («lemma:collinearorder» B F C h88).1
      have h92 : NE B F := («lemma:betweennotequal» U B F h65).1
      have h93 : NE F B := «lemma:inequalitysymmetric» B F h92
      have h94 : CO B A C := «lemma:collinear4» F B A C h90 h91 h93
      have h95 : CO A B C := («lemma:collinearorder» B A C h94).1
      have h96 : NC A B C := h9.2.2.2.2.2.2.2
      exact nc_co_false h96 h95
    exact nc_of_not_co hf
  have h98 : RA B D V := «lemma:ray3» B C D V h5 h11
  have h99 : RA B F W := h53
  have h100 : RA b d v := «lemma:ray3» b c d v h7 h13
  have h101 : RA b f w := h82
  have h102 : EE B V b v := h9.2.2.2.2.2.1
  have h103 : EE B W b w := h27
  have h104 : EE V W v w := h33
  have h105 : EA D B F d b f := ⟨V, W, v, w, h98, h99, h100, h101, h102, h103, h104, h97⟩
  exact h105

end Euclid
