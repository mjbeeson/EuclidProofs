import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelPasch» (A B C D E : 𝕄) (h1 : PG A B C D) (h2 : BE A D E) :
    ∃ X, (BE B X E) ∧ (BE C X D) := by
  have h3 : PR A B C D := h1.1
  have h4 : PR A D B C := h1.2
  have h5 : PR C D A B := «lemma:parallelsymmetric» A B C D h3
  have h6 : TP C D A B := «lemma:paralleldef2B» C D A B h5
  have h7 : SS A B C D := h6.2.2.2
  have h8 : SS B A C D := («lemma:samesidesymmetric» A B C D h7).1
  have h9 : D = D := «cn:equalityreflexive» D
  have h10 : NE A D := («lemma:betweennotequal» A D E h2).2.1
  have h11 : CO A D D := Or.inr (Or.inr (Or.inl h9))
  have h12 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h13 : CO D D E := «lemma:collinear4» A D D E h11 h12 h10
  have h14 : CO E D D := («lemma:collinearorder» D D E h13).2.2.1
  have h15 : CO C D D := Or.inr (Or.inr (Or.inl h9))
  have h16 : NC A C D := («lemma:parallelNC» A B C D h3).2.1
  have h17 : NC C D A := («lemma:NCorder» A C D h16).2.1
  have h18 : (BE A D E) ∧ (CO C D D) ∧ (NC C D A) := ⟨h2, h15, h17⟩
  have h19 : OS A C D E := ⟨D, h2, h15, h17⟩
  have h20 : OS B C D E := «lemma:planeseparation» B A C D E h8 h19
  obtain ⟨H, h21⟩ := id h20
  have h22 : BE B H E := h21.1
  have h23 : CO C D H := h21.2.1
  have h24 : BE E H B := «axiom:betweennesssymmetry» B H E h22
  have h25 : CO D C H := («lemma:collinearorder» C D H h23).1
  have h26 : PR A D B C := h4
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h27'⟩ := id h26
  have h27 : NE A D := h27'.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h28'⟩ := id h26
  have h28 : ¬(ME A D B C) := h28'.2.2.2.2.2.2.2.2.1
  have h43 : ¬(ME E D C B) := by
    intro h29
    obtain ⟨p, h30⟩ := id h29
    have h31 : NE E D := h30.1
    have h32 : NE C B := h30.2.1
    have h33 : NE B C := «lemma:inequalitysymmetric» C B h32
    have h34 : CO E D p := h30.2.2.1
    have h35 : CO C B p := h30.2.2.2
    have h36 : CO B C p := («lemma:collinearorder» C B p h35).1
    have h37 : CO A D E := h12
    have h38 : CO E D A := («lemma:collinearorder» A D E h37).2.2.2.2
    have h39 : CO D A p := «lemma:collinear4» E D A p h38 h34 h31
    have h40 : CO A D p := («lemma:collinearorder» D A p h39).1
    have h41 : (NE A D) ∧ (NE B C) ∧ (CO A D p) ∧ (CO B C p) := ⟨h10, h33, h40, h36⟩
    have h42 : ME A D B C := ⟨p, h27, h33, h40, h36⟩
    exact h28 h42
  have h44 : C = C := «cn:equalityreflexive» C
  have h45 : NE D E := («lemma:betweennotequal» A D E h2).1
  have h46 : NE E D := «lemma:inequalitysymmetric» D E h45
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h47'⟩ := id h26
  have h47 : NE B C := h47'.2.1
  have h48 : NE C B := «lemma:inequalitysymmetric» B C h47
  have h49 : CO C C B := Or.inl h44
  have h50 : CO E D D := h14
  have h51 : BE D H C := «lemma:collinearbetween» E D D C C B H h50 h49 h46 h48 h46 h48 h43 h24 h25
  have h52 : BE C H D := «axiom:betweennesssymmetry» D H C h51
  have h53 : (BE B H E) ∧ (BE C H D) := ⟨h22, h52⟩
  exact ⟨H, h53⟩

end Euclid
