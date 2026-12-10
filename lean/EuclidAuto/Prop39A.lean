import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop04
import EuclidAuto.Prop10
import EuclidAuto.Prop15
import EuclidAuto.Prop27B
import EuclidAuto.Prop37
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:39A» (A B C D M : 𝕄) (h1 : TR A B C) (h2 : ET A B C D B C) (h3 : BE A M C) (h4 : RA B D M) :
    PR A D B C := by
  have h5 : NC A B C := h1
  obtain ⟨m, h7⟩ := «proposition:10» A B (by bk)
  have h10 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m B by bk)))))
  have h13 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h15 : NC A m C := «lemma:NChelper» A B C A m h5 h13 (by bk) (by bk)
  obtain ⟨H, h18⟩ := «lemma:extension» C m m C (by bk) (by bk)
  have h41 : NC B A H := by
    have hf : (CO B A H) → False := by
      intro h26
      have h27 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m B by bk)))))
      have h30 : CO A H m := «lemma:collinear4» B A H m h26 (by bk) (by bk)
      have h32 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C m H by bk)))))
      have h36 : CO m A C := «lemma:collinear4» H m A C (by bk) (by bk) (by bk)
      have h40 : CO A B C := «lemma:collinear4» m A B C (by bk) h36 (by bk)
      exact nc_co_false h5 h40
    exact nc_of_not_co hf
  obtain ⟨E, h42⟩ := «postulate:Euclid5» C m H B A M (by bk) (by bk) (by bk) (by bk) (by bk) h41
  have h45 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C m H by bk)))))
  have h48 : CO m C m := Or.inr (Or.inl (show m = m by bk))
  have h51 : NC m H A := «lemma:NChelper» m C A m H (by bk) h48 (by bk) (by bk)
  have h53 : EA A m H C m B := («proposition:15» A m B H C (by bk) (by bk) (by bk)).1
  have h55 : CO A m B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A m B by bk)))))
  have h58 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h60 : NC m B C := «lemma:NChelper» A B C m B h5 (by bk) h58 (by bk)
  have h62 : EA H m A C m B := «lemma:equalanglestransitive» H m A A m H C m B (by bk) h53
  have h66 : EA m H A m C B := («proposition:04» m H m C A B (by bk) (by bk) h62).2.1
  have h70 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h71 : RA C m H := «lemma:ray4» C H m (Or.inr (Or.inr ((show BE C m H by bk)))) (by bk)
  have h72 : EA m H A H C B := «lemma:equalangleshelper» m H A m C B H B h66 h71 h70
  have h76 : RA H A A := «lemma:ray4» H A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h79 : RA H m C := «lemma:ray4» H C m (Or.inr (Or.inr ((show BE H m C by bk)))) (by bk)
  have h80 : EA H C B C H A := «lemma:equalangleshelper» H C B m H A C A (by bk) h79 h76
  have h82 : EA A H C B C H := «lemma:equalanglesflip» C H A H C B (by bk)
  have h83 : NC B C H := «lemma:equalanglesNC» A H C B C H h82
  have h85 : EA A H C H C B := «lemma:equalanglestransitive» A H C B C H H C B h82 (by bk)
  have h86 : CO C m H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C m H by bk)))))
  have h90 : CO H m H := Or.inr (Or.inl (show H = H by bk))
  have h93 : NC H C A := «lemma:NChelper» H m A H C (by bk) h90 (by bk) (by bk)
  have h94 : OS A H C B := ⟨m, (show BE A m B by bk), (show CO H C m by bk), h93⟩
  have h95 : PR A H C B := «proposition:27B» A H C B h85 h94
  have h96 : CO H A E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H A E by bk)))))
  have h98 : CO A H A := Or.inr (Or.inl (show A = A by bk))
  have h101 : PR C B A E := «lemma:collinearparallel2» C B A H A E (by bk) h98 (by bk) (by bk)
  have h104 : ET A B C E B C := «proposition:37» A E B C (by bk)
  have h105 : ET D B C A B C := «axiom:ETsymmetric» A B C D B C h2
  have h106 : ET D B C E B C := «axiom:ETtransitive» D B C A B C E B C h105 h104
  have h108 : RA B M D := «lemma:ray5» B D M (by bk)
  have h111 : RA B M E := «lemma:ray4» B E M (Or.inr (Or.inr ((show BE B M E by bk)))) (by bk)
  have h112 : RA B D E := «lemma:ray3» B M D E h108 h111
  have h113 : (BE B E D) ∨ (D = E) ∨ (BE B D E) := «lemma:ray1» B D E h112
  have h129 : PR A D B C := by
    rcases h113 with h115 | h120 | h123
    · have h118 : PR A D B C := by
        have hf : (¬(PR A D B C)) → False := by
          intro h116
          have h117 : ¬(ET D B C E B C) := «axiom:deZolt1» B E D C h115
          exact h117 h106
        exact Classical.byContradiction hf
      exact h118
    · have h121 : PR A D B C := by have hr := (show PR A E B C by bk); subst h120; exact hr
      exact h121
    · have h127 : PR A D B C := by
        have hf : (¬(PR A D B C)) → False := by
          intro h124
          have h125 : ¬(ET E B C D B C) := «axiom:deZolt1» B D E C h123
          have h126 : ET E B C D B C := «axiom:ETsymmetric» D B C E B C h106
          exact h125 h126
        exact Classical.byContradiction hf
      exact h127
  exact h129

end Euclid
