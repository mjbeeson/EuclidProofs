import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_extension
import EuclidAuto.L_parallelcollinear
import EuclidAuto.L_tarskiparallelflip
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paralleldef2B» (A B C D : 𝕄) (h1 : PR A B C D) :
    TP A B C D := by
  obtain ⟨a, b, c, d, e, h2⟩ := id h1
  have h50 : ¬(ME a b C D) := by
    intro h15
    obtain ⟨R, h16⟩ := id h15
    have h22 : CO B a b := «lemma:collinear4» A B a b (by bk) (by bk) (by bk)
    have h24 : CO a B R := «lemma:collinear4» b a B R (by bk) (by bk) (by bk)
    have h45 : CO A B R := by
      have hor : (NE a B) ∨ (a = B) := Classical.byCases (fun h : NE a B => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
      rcases hor with h27 | h31
      · have h28 : CO B R A := «lemma:collinear4» a B R A h24 (by bk) h27
        exact (show CO A B R by bk)
      · have h35 : CO A a b := «lemma:collinear4» B A a b (by bk) (by bk) (by bk)
        have h38 : CO a A R := «lemma:collinear4» b a A R (by bk) (by bk) (by bk)
        have h40 : NE A a := by have hr := (show NE A B by bk); subst h31; exact hr
        have h42 : CO A R B := «lemma:collinear4» a A R B h38 (by bk) (by bk)
        exact (show CO A B R by bk)
    have h48 : ME A B C D := ⟨R, (show NE A B by bk), (show NE C D by bk), h45, (show CO C D R by bk)⟩
    exact (show ¬(ME A B C D) by bk) h48
  obtain ⟨P, h51⟩ := «lemma:extension» e b e b (by bk) (by bk)
  have h55 : BE P b c := «lemma:3.7b» P b e c (by bk) (by bk)
  have h99 : NC a d P := by
    have hf : (CO a d P) → False := by
      intro h57
      have h58 : CO a e d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE a e d by bk)))))
      have h61 : CO d P e := «lemma:collinear4» a d P e h57 (by bk) (by bk)
      have h63 : CO e b P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE e b P by bk)))))
      have h66 : CO P d b := «lemma:collinear4» e P d b (by bk) (by bk) (by bk)
      have h89 : NE d P := by
        intro h69
        have h70 : CO c b P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE c b P by bk)))))
        have h71 : CO c b d := by subst h69; exact h70
        have h72 : CO b e c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE b e c by bk)))))
        have h75 : CO b d e := «lemma:collinear4» c b d e h71 (by bk) (by bk)
        have h80 : CO e a b := «lemma:collinear4» d e a b (by bk) (by bk) (by bk)
        have h81 : CO a e d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE a e d by bk)))))
        have h85 : CO a b d := «lemma:collinear4» e a b d h80 (by bk) (by bk)
        have h87 : ME a b C D := ⟨d, (show NE a b by bk), (show NE C D by bk), h85, (show CO C D d by bk)⟩
        exact (show ¬(ME a b C D) by bk) h87
      have h90 : CO P b a := «lemma:collinear4» d P b a (by bk) (by bk) h89
      have h91 : CO P b c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h55))))
      have h94 : CO b a c := «lemma:collinear4» P b a c h90 h91 (by bk)
      have h97 : ME a b C D := ⟨c, (show NE a b by bk), (show NE C D by bk), (show CO a b c by bk), (show CO C D c by bk)⟩
      exact (show ¬(ME a b C D) by bk) h97
    exact nc_of_not_co hf
  obtain ⟨M, h100⟩ := «postulate:Pasch-outer» P b e a d (by bk) (by bk) h99
  have h104 : CO a b M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE a b M by bk)))))
  have h107 : CO B a b := «lemma:collinear4» A B a b (by bk) (by bk) (by bk)
  have h111 : CO a B M := «lemma:collinear4» b a B M (by bk) (by bk) (by bk)
  have h129 : CO A B M := by
    have hor : (NE a B) ∨ (a = B) := Classical.byCases (fun h : NE a B => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h114 | h118
    · have h115 : CO B M A := «lemma:collinear4» a B M A h111 (by bk) h114
      exact (show CO A B M by bk)
    · have h119 : NE A a := by have hr := (show NE A B by bk); subst h118; exact hr
      have h120 : CO A a b := by have hr := (show CO A B b by bk); subst h118; exact hr
      have h123 : CO a A M := «lemma:collinear4» b a A M (by bk) (by bk) (by bk)
      have h126 : CO A M B := «lemma:collinear4» a A M B h123 (by bk) (by bk)
      exact (show CO A B M by bk)
  have h134 : NC A B c := by
    have hf : (CO A B c) → False := by
      intro h132
      have h133 : ME A B C D := ⟨c, (show NE A B by bk), (show NE C D by bk), h132, (show CO C D c by bk)⟩
      exact (show ¬(ME A B C D) by bk) h133
    exact nc_of_not_co hf
  have h137 : NC A B d := by
    have hf : (CO A B d) → False := by
      intro h135
      have h136 : ME A B C D := ⟨d, (show NE A B by bk), (show NE C D by bk), h135, (show CO C D d by bk)⟩
      exact (show ¬(ME A B C D) by bk) h136
    exact nc_of_not_co hf
  have h139 : SS c d A B := ⟨P, b, M, (show CO A B b by bk), h129, (show BE c b P by bk), (show BE d M P by bk), h134, h137⟩
  have h156 : ¬(ME A B c d) := by
    intro h140
    obtain ⟨R, h141⟩ := id h140
    have h145 : CO D c d := «lemma:collinear4» C D c d (by bk) (by bk) (by bk)
    have h149 : CO C c d := «lemma:collinear4» D C c d (by bk) (by bk) (by bk)
    have h153 : CO C D R := «lemma:collinear5» c d C D R (by bk) (by bk) (by bk) (by bk)
    have h154 : ME A B C D := ⟨R, (show NE A B by bk), (show NE C D by bk), (show CO A B R by bk), h153⟩
    exact (show ¬(ME A B C D) by bk) h154
  have h158 : TP A B c d := ⟨(show NE A B by bk), (show NE c d by bk), h156, h139⟩
  have h162 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h163 : CO c d C := «lemma:collinear5» C D c d C (by bk) (by bk) (by bk) h162
  have h177 : TP A B C D := by
    have hf : (¬(TP A B C D)) → False := by
      intro h164
      have h172 : C = d := by
        have hf : (NE C d) → False := by
          intro h166
          have h167 : TP A B C d := «lemma:parallelcollinear» A B c d C h158 h163 h166
          have h168 : TP A B d C := («lemma:tarskiparallelflip» A B C d h167).2.1
          have h170 : TP A B D C := «lemma:parallelcollinear» A B d C D h168 (by bk) (by bk)
          have h171 : TP A B C D := («lemma:tarskiparallelflip» A B D C h170).2.1
          exact h164 h171
        exact Classical.byContradiction hf
      have h173 : TP A B c C := by subst h172; exact h158
      have h175 : TP A B D C := «lemma:parallelcollinear» A B c C D h173 (by bk) (by bk)
      have h176 : TP A B C D := («lemma:tarskiparallelflip» A B D C h175).2.1
      exact h164 h176
    exact Classical.byContradiction hf
  exact h177

end Euclid
