import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:parallelPasch» (A B C D E : 𝕄) (h1 : PG A B C D) (h2 : BE A D E) :
    ∃ X, (BE B X E) ∧ (BE C X D) := by
  have h3 : PR A B C D := h1.1
  have h4 : PR A D B C := h1.2
  have h6 : TP C D A B := «lemma:paralleldef2B» C D A B (by bk)
  have h7 : SS A B C D := h6.2.2.2
  have h11 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h12 : CO A D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h13 : CO D D E := «lemma:collinear4» A D D E h11 h12 (by bk)
  have h15 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h16 : NC A C D := («lemma:parallelNC» A B C D h3).2.1
  have h19 : OS A C D E := ⟨D, h2, h15, (show NC C D A by bk)⟩
  have h20 : OS B C D E := «lemma:planeseparation» B A C D E (by bk) h19
  obtain ⟨H, h21⟩ := id h20
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h27'⟩ := (show PR A D B C by bk)
  have h27 : NE A D := h27'.1
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h28'⟩ := (show PR A D B C by bk)
  have h28 : ¬(ME A D B C) := h28'.2.2.2.2.2.2.2.2.1
  have h43 : ¬(ME E D C B) := by
    intro h29
    obtain ⟨p, h30⟩ := id h29
    have h39 : CO D A p := «lemma:collinear4» E D A p (by bk) (by bk) (by bk)
    have h42 : ME A D B C := ⟨p, h27, (show NE B C by bk), (show CO A D p by bk), (show CO B C p by bk)⟩
    exact h28 h42
  obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h47'⟩ := (show PR A D B C by bk)
  have h47 : NE B C := h47'.2.1
  have h49 : CO C C B := Or.inl (show C = C by bk)
  have h51 : BE D H C := «lemma:collinearbetween» E D D C C B H (by bk) h49 (by bk) (by bk) (by bk) (by bk) h43 (by bk) (by bk)
  exact ⟨H, (show (BE B H E) ∧ (BE C H D) by bk)⟩

end Euclid
