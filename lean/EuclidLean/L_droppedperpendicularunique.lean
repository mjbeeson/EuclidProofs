import EuclidLean.Basic
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_altitudebisectsbase
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_midpointunique
import EuclidLean.L_rightreverse

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:droppedperpendicularunique» (A M P J : 𝕄) (h1 : RR A M P) (h2 : RR A J P) (h3 : CO A M J) :
    M = J := by
  have h42 : M = J := by
    have hf : (NE M J) → False := by
      intro h4
      have h5 : NE J M := «lemma:inequalitysymmetric» M J h4
      obtain ⟨E, h6⟩ := «lemma:extension» M J M J h4 h4
      have h7 : BE M J E := h6.1
      have h8 : NE M E := («lemma:betweennotequal» M J E h7).2.2
      obtain ⟨F, h9⟩ := «lemma:extension» J M M E h5 h8
      have h10 : EE M F M E := h9.2
      have h11 : BE J M F := h9.1
      have h12 : BE E J M := «axiom:betweennesssymmetry» M J E h7
      have h13 : BE E J F := «lemma:3.7b» E J M F h12 h11
      have h14 : BE F J E := «axiom:betweennesssymmetry» E J F h13
      have h15 : BE E M F := «lemma:3.7a» E J M F h12 h11
      have h16 : NE J F := («lemma:betweennotequal» E J F h13).1
      have h17 : NE F J := «lemma:inequalitysymmetric» J F h16
      have h18 : CO J M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
      have h19 : CO M J F := («lemma:collinearorder» J M F h18).1
      have h20 : CO M J A := («lemma:collinearorder» A M J h3).2.1
      have h21 : NE J M := («lemma:betweennotequal» E J M h12).1
      have h22 : NE M J := «lemma:inequalitysymmetric» J M h21
      have h23 : CO J F A := «lemma:collinear4» M J F A h19 h20 h22
      have h24 : CO A J F := («lemma:collinearorder» J F A h23).2.2.1
      have h25 : RR F J P := «lemma:collinearright» A J P F h2 h24 h17
      have h26 : CO J M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
      have h27 : CO J M A := («lemma:collinearorder» M J A h20).1
      have h28 : CO M F A := «lemma:collinear4» J M F A h26 h27 h21
      have h29 : CO A M F := («lemma:collinearorder» M F A h28).2.2.1
      have h30 : NE M F := («lemma:betweennotequal» E M F h15).1
      have h31 : NE F M := «lemma:inequalitysymmetric» M F h30
      have h32 : RR F M P := «lemma:collinearright» A M P F h1 h29 h31
      have h33 : EE F M M E := («lemma:congruenceflip» M F M E h10).2.1
      have h34 : RR F M P := «lemma:collinearright» A M P F h1 h29 h31
      have h35 : BE F M E := «axiom:betweennesssymmetry» E M F h15
      have h36 : EE F P E P := «lemma:rightreverse» F M P E h34 h35 h33
      have h37 : MI F J E := «lemma:altitudebisectsbase» F J E P h14 h36 h25
      have h38 : BE F M E := «axiom:betweennesssymmetry» E M F h15
      have h39 : EE F M M E := («lemma:congruenceflip» M F M E h10).2.1
      have h40 : MI F M E := ⟨h38, h39⟩
      have h41 : J = M := «lemma:midpointunique» F J E M h37 h40
      exact h5 h41
    exact Classical.byContradiction hf
  exact h42

end Euclid
