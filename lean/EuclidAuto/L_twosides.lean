import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_Pasch
import EuclidAuto.L_collinear5
import EuclidAuto.L_extension
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twosides» (A B P Q : 𝕄) (h1 : NE A B) (h2 : NE P Q) (h3 : NC A B P) (h4 : NC A B Q) :
    (SS P Q A B) ∨ (OS P A B Q) := by
  have h13 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h14 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h18 : CO P A P := Or.inr (Or.inl (show P = P by bk))
  have h19 : CO P B P := Or.inr (Or.inl (show P = P by bk))
  have h90 : (SS P Q A B) ∨ (OS P A B Q) := by
    have hor : (NC P A Q) ∨ (CO P A Q) := Classical.byCases (fun h : NC P A Q => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
    rcases hor with h21 | h51
    · obtain ⟨X, h22⟩ := «lemma:extension» P A P A (by bk) (by bk)
      have h25 : CO P A X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A X by bk)))))
      have h26 : NC P X Q := «lemma:NChelper» P A Q P X h21 h18 h25 (by bk)
      have h28 : TR Q P X := (show NC Q P X by bk)
      have h29 : NC P X B := «lemma:NChelper» P A B P X (by bk) h18 h25 (by bk)
      obtain ⟨Y, h30⟩ := «lemma:Pasch» Q P X A B h28 (by bk) h29
      have h49 : (SS P Q A B) ∨ (OS P A B Q) := by
        rcases (show (BE Q Y P) ∨ (BE Q Y X) ∨ (Y = Q) by bk) with h34 | h39 | h43
        · have h36 : OS P A B Q := ⟨Y, (show BE P Y Q by bk), (show CO A B Y by bk), h3⟩
          exact (show (SS P Q A B) ∨ (OS P A B Q) by bk)
        · have h40 : SS P Q A B := ⟨X, A, Y, h13, (show CO A B Y by bk), (show BE P A X by bk), h39, h3, h4⟩
          exact (show (SS P Q A B) ∨ (OS P A B Q) by bk)
        · have h47 : (SS P Q A B) ∨ (OS P A B Q) := by
            have hf : (¬((SS P Q A B) ∨ (OS P A B Q))) → False := by
              intro h44
              have h45 : CO A B Q := by have hr := (show CO A B Y by bk); subst h43; exact hr
              exact nc_co_false (show NC A B Q by bk) h45
            exact Classical.byContradiction hf
          exact h47
      exact h49
    · have h59 : NC P B Q := by
        have hf : (CO P B Q) → False := by
          intro h52
          have h56 : CO P Q P := Or.inr (Or.inl (show P = P by bk))
          have h57 : CO A B P := «lemma:collinear5» P Q A B P h2 (by bk) (by bk) h56
          exact nc_co_false (show NC A B P by bk) h57
        exact nc_of_not_co hf
      obtain ⟨X, h60⟩ := «lemma:extension» P B P B (by bk) (by bk)
      have h63 : CO P B X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P B X by bk)))))
      have h64 : NC P X Q := «lemma:NChelper» P B Q P X h59 h19 h63 (by bk)
      have h66 : TR Q P X := (show NC Q P X by bk)
      have h67 : NC P X A := «lemma:NChelper» P B A P X (by bk) h19 h63 (by bk)
      obtain ⟨Y, h68⟩ := «lemma:Pasch» Q P X B A h66 (by bk) h67
      have h88 : (SS P Q A B) ∨ (OS P A B Q) := by
        rcases (show (BE Q Y P) ∨ (BE Q Y X) ∨ (Y = Q) by bk) with h73 | h78 | h82
        · have h75 : OS P A B Q := ⟨Y, (show BE P Y Q by bk), (show CO A B Y by bk), h3⟩
          exact (show (SS P Q A B) ∨ (OS P A B Q) by bk)
        · have h79 : SS P Q A B := ⟨X, B, Y, h14, (show CO A B Y by bk), (show BE P B X by bk), h78, h3, h4⟩
          exact (show (SS P Q A B) ∨ (OS P A B Q) by bk)
        · have h86 : (SS P Q A B) ∨ (OS P A B Q) := by
            have hf : (¬((SS P Q A B) ∨ (OS P A B Q))) → False := by
              intro h83
              have h84 : CO A B Q := by have hr := (show CO A B Y by bk); subst h82; exact hr
              exact nc_co_false (show NC A B Q by bk) h84
            exact Classical.byContradiction hf
          exact h86
      exact h88
  exact h90

end Euclid
