import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:trapezoiddiagonals» (A B C D E : 𝕄) (h1 : PG A B C D) (h2 : BE A E D) :
    ∃ X, (BE B X D) ∧ (BE C X E) := by
  have h3 : PR A B C D := h1.1
  have h4 : PR A D B C := h1.2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h5'⟩ := id h3
  have h5 : ¬(ME A B C D) := h5'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h6'⟩ := id h3
  have h6 : NE A B := h6'.1
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h7'⟩ := id h3
  have h7 : NE C D := h7'.2.1
  obtain ⟨M, h8⟩ := «lemma:diagonalsbisect» A B C D h1
  have h9 : MI A M C := h8.1
  have h10 : MI B M D := h8.2
  have h11 : BE A M C := h9.1
  have h12 : EE A M M C := h9.2
  have h13 : BE B M D := h10.1
  have h14 : EE B M M D := h10.2
  have h15 : EE B M D M := («lemma:congruenceflip» B M M D h14).2.2
  have h16 : B = B := «cn:equalityreflexive» B
  have h22 : NC B D C := by
    have hf : (CO B D C) → False := by
      intro h17
      have h18 : CO C D B := («lemma:collinearorder» B D C h17).2.2.2.2
      have h19 : CO A B B := Or.inr (Or.inr (Or.inl h16))
      have h20 : ME A B C D := ⟨B, h6, h7, h19, h18⟩
      have h21 : ¬(ME A B C D) := h5
      exact h21 h20
    exact nc_of_not_co hf
  have h23 : EE M A M C := («lemma:congruenceflip» A M M C h12).2.1
  obtain ⟨P, h24⟩ := «postulate:Euclid5» A M C B D E h11 h13 h2 h15 h23 h22
  have h25 : BE B E P := h24.1
  have h26 : BE C D P := h24.2
  have h38 : NC B P C := by
    have hf : (CO B P C) → False := by
      intro h27
      have h28 : CO P C B := («lemma:collinearorder» B P C h27).2.1
      have h29 : CO C D P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))
      have h30 : CO P C D := («lemma:collinearorder» C D P h29).2.2.1
      have h31 : NE C P := («lemma:betweennotequal» C D P h26).2.2
      have h32 : NE P C := «lemma:inequalitysymmetric» C P h31
      have h33 : CO C B D := «lemma:collinear4» P C B D h28 h30 h32
      have h34 : CO C D B := («lemma:collinearorder» C B D h33).2.2.2.1
      have h35 : CO A B B := Or.inr (Or.inr (Or.inl h16))
      have h36 : ME A B C D := ⟨B, h6, h7, h35, h34⟩
      have h37 : ¬(ME A B C D) := h5
      exact h37 h36
    exact nc_of_not_co hf
  obtain ⟨H, h39⟩ := «postulate:Pasch-inner» B E P C D h25 h26 h38
  exact ⟨H, h39⟩

end Euclid
