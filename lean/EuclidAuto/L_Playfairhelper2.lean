import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_NChelper
import EuclidAuto.L_Playfairhelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crisscross
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:Playfairhelper2» (A B C D E : 𝕄) (h1 : PR A B C D) (h2 : PR A B C E) (h3 : CR A D B C) :
    CO C D E := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h4'⟩ := id h2
  have h4 : NE A B := h4'.1
  have h11 : (CR A E B C) ∨ (CR A C E B) := by
    have hf : (¬((CR A E B C) ∨ (CR A C E B))) → False := by
      intro h5
      have h6 : (¬(CR A E B C)) ∧ (¬(CR A C E B)) := ⟨fun h => h5 (Or.inl h), fun h => h5 (Or.inr (h))⟩
      have h10 : CR A C E B := «lemma:crisscross» A B E C (by bk) (by bk)
      exact (show ¬(CR A C E B) by bk) h10
    exact Classical.byContradiction hf
  obtain ⟨M, h12⟩ := id h3
  have h100 : CO C D E := by
    rcases h11 with h15 | h18
    · have h16 : CO C D E := «lemma:Playfairhelper» A B C D E h1 h2 h3 h15
      exact h16
    · obtain ⟨m, h19⟩ := id h18
      obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h22'⟩ := id h2
      have h22 : NE C E := h22'.2.1
      obtain ⟨e, h24⟩ := «lemma:extension» E C E C (by bk) (by bk)
      have h26 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E C e by bk)))))
      have h30 : PR A B e C := «lemma:collinearparallel» A B E C e (by bk) h26 (by bk)
      have h32 : NC A B C := («lemma:parallelNC» A B C e (by bk)).1
      obtain ⟨H, h34⟩ := «postulate:Pasch-inner» B M C A m (by bk) (by bk) (by bk)
      have h35 : NC A E C := («lemma:parallelNC» A B E C (by bk)).2.1
      have h36 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E C e by bk)))))
      have h40 : CO C E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
      have h42 : NC E e A := «lemma:NChelper» C E A E e (by bk) h40 (by bk) (by bk)
      obtain ⟨F, h45⟩ := «postulate:Pasch-outer» A m C E e (by bk) (by bk) h42
      have h49 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E m F by bk)))))
      have h50 : CO E m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E m B by bk)))))
      have h55 : CO E F B := «lemma:collinear4» m E F B (by bk) (by bk) (by bk)
      have h60 : CO e E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
      have h62 : CO B B A := Or.inl (show B = B by bk)
      have h69 : PR A B e E := «lemma:collinearparallel» A B C E e (by bk) (by bk) (by bk)
      obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h72'⟩ := (show PR e E B A by bk)
      have h72 : ¬(ME e E B A) := h72'.2.2.2.2.2.2.2.2.1
      have h73 : BE E F B := «lemma:collinearbetween» e E E B B A F h60 h62 (by bk) (by bk) (by bk) (by bk) h72 (by bk) (by bk)
      have h76 : NC B E C := («lemma:parallelNC» A B E C (by bk)).2.2.1
      have h78 : CO E C e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E C e by bk)))))
      have h80 : CO E C E := Or.inr (Or.inl (show E = E by bk))
      have h81 : NC E e B := «lemma:NChelper» E C B E e (by bk) h80 h78 (by bk)
      obtain ⟨K, h83⟩ := «postulate:Pasch-inner» B F E e C (by bk) (by bk) (by bk)
      have h87 : BE e K A := «lemma:3.6b» e K F A (by bk) (by bk)
      have h92 : CR A e B C := ⟨K, (show BE A K e by bk), (show BE B K C by bk)⟩
      have h93 : CO C D e := «lemma:Playfairhelper» A B C D e h1 (by bk) h3 h92
      have h98 : CO C D E := «lemma:collinear4» e C D E (by bk) (by bk) (by bk)
      exact h98
  exact h100

end Euclid
