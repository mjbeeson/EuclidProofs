import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crisscross
import EuclidAuto.L_parallelNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:30helper» (A B E F G H : 𝕄) (h1 : PR A B E F) (h2 : BE A G B) (h3 : BE E H F) (h4 : ¬(CR A F G H)) :
    CR A E G H := by
  have h5 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
  have h6 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h17 : PR A B H E := «lemma:collinearparallel» A B F E H (by bk) (by bk) (by bk)
  have h18 : PR A B H F := «lemma:collinearparallel» A B E F H h1 (by bk) (by bk)
  have h21 : PR H F G A := «lemma:collinearparallel» H F B A G (by bk) (by bk) (by bk)
  have h25 : CR A H F G := «lemma:crisscross» A G F H (by bk) h4
  obtain ⟨M, h26⟩ := id h25
  have h28 : NC A E F := («lemma:parallelNC» A B E F h1).2.1
  obtain ⟨p, h31⟩ := «postulate:Pasch-outer» A M H F E (by bk) (by bk) (by bk)
  have h35 : CO F M G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F M G by bk)))))
  have h36 : CO F M p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F M p by bk)))))
  have h38 : CO M G p := «lemma:collinear4» F M G p h35 h36 (by bk)
  have h42 : CO p G F := «lemma:collinear4» M p G F (by bk) (by bk) (by bk)
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h51'⟩ := (show PR A B H E by bk)
  have h51 : ¬(ME A B H E) := h51'.2.2.2.2.2.2.2.2.1
  have h52 : BE G p F := «lemma:collinearbetween» A G B H F E p (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h51 (by bk) (by bk)
  have h55 : BE M p G := «lemma:3.6a» F M p G (by bk) (by bk)
  have h57 : NC A G H := («lemma:parallelNC» A G H F (by bk)).1
  obtain ⟨m, h59⟩ := «postulate:Pasch-outer» G p M A H (by bk) (by bk) (by bk)
  have h62 : CO A p m := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A p m by bk)))))
  have h63 : CO A p E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A p E by bk)))))
  have h65 : CO p m E := «lemma:collinear4» A p m E h62 h63 (by bk)
  have h68 : CO m E A := «lemma:collinear4» p m E A h65 (by bk) (by bk)
  have h74 : PR H F B G := «lemma:collinearparallel» H F A G B (by bk) (by bk) (by bk)
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h77'⟩ := (show PR G B F H by bk)
  have h77 : ¬(ME G B F H) := h77'.2.2.2.2.2.2.2.2.1
  have h83 : BE A m E := «lemma:collinearbetween» G A B F E H m (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h77 (by bk) (by bk)
  have h84 : CR A E G H := ⟨m, h83, (show BE G m H by bk)⟩
  exact h84

end Euclid
