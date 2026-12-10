import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_nothreeoncircle

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.02converse» (J E R S A B C : 𝕄) (h1 : CI J E R S) (h2 : NE R S) (h3 : ON A J) (h4 : ON B J) (h5 : NE A B) (h6 : CO A B C) (h7 : IC C J) :
    BE A C B := by
  have h8 : ¬(ON C J) := «lemma:insidenoton» J E R S C h1 h7 h2
  have h11 : NE C A := by
    intro h9
    have h10 : ON C J := by subst h9; exact h3
    exact h8 h10
  have h12 : NE A C := «lemma:inequalitysymmetric» C A h11
  obtain ⟨P, Q, h13⟩ := «postulate:line-circle» J E R S C A h1 h7 h12
  have h14 : CO A C P := h13.1
  have h15 : BE A C Q := h13.2.1
  have h16 : ON P J := h13.2.2.1
  have h17 : ON Q J := h13.2.2.2.1
  have h18 : BE P C Q := h13.2.2.2.2
  have h19 : CO A C Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  have h20 : CO C A Q := («lemma:collinearorder» A C Q h19).1
  have h21 : CO C A B := («lemma:collinearorder» A B C h6).2.2.1
  have h22 : CO A B Q := «lemma:collinear4» C A B Q h21 h20 h11
  have h23 : CO Q A B := («lemma:collinearorder» A B Q h22).2.2.1
  have h24 : NE A Q := («lemma:betweennotequal» A C Q h15).2.2
  have h25 : B = Q := «lemma:nothreeoncircle» J E R S A B Q h1 h2 h3 h4 h17 h23 h5 h24
  have h26 : Q = B := «lemma:equalitysymmetric» B Q h25
  have h27 : BE P C B := by subst h25; exact h18
  have h28 : BE B C P := «axiom:betweennesssymmetry» P C B h27
  have h29 : CO C B A := («lemma:collinearorder» C A B h21).2.2.2.1
  have h30 : NE B A := «lemma:inequalitysymmetric» A B h5
  have h31 : NE P B := («lemma:betweennotequal» P C B h27).2.2
  have h32 : NE B P := «lemma:inequalitysymmetric» P B h31
  have h33 : CO C B A := («lemma:collinearorder» C A B h21).2.2.2.1
  have h34 : CO C A P := («lemma:collinearorder» A C P h14).1
  have h35 : CO A B P := «lemma:collinear4» C A B P h21 h34 h11
  have h36 : CO P B A := («lemma:collinearorder» A B P h35).2.2.2.2
  have h37 : A = P := «lemma:nothreeoncircle» J E R S B A P h1 h2 h4 h3 h16 h36 h30 h32
  have h38 : P = A := «lemma:equalitysymmetric» A P h37
  have h39 : BE A C B := by subst h25; exact h15
  exact h39

end Euclid
