import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_9_5a
import EuclidAuto.L_9_5b
import EuclidAuto.L_collinear4
import EuclidAuto.L_ray1
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:9.5» (P A B C R Q : 𝕄) (h1 : OS P A B C) (h2 : RA R Q P) (h3 : CO A B R) :
    OS Q A B C := by
  have h4 : (BE R P Q) ∨ (Q = P) ∨ (BE R Q P) := «lemma:ray1» R Q P h2
  have h112 : OS Q A B C := by
    have hor : (NC C P R) ∨ (CO C P R) := Classical.byCases (fun h : NC C P R => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
    rcases hor with h6 | h29
    · have h27 : OS Q A B C := by
        rcases h4 with h8 | h21 | h24
        · have h18 : NC R Q C := by
            have hf : (CO R Q C) → False := by
              intro h9
              have h11 : CO R Q P := «lemma:rayimpliescollinear» R Q P h2
              have h15 : CO R C P := «lemma:collinear4» Q R C P (by bk) (by bk) (by bk)
              exact nc_co_false (show NC C P R by bk) (show CO C P R by bk)
            exact nc_of_not_co hf
          have h19 : OS Q A B C := «lemma:9.5a» P A B C R Q h1 h8 h18 h3
          exact h19
        · have h22 : OS Q A B C := by subst h21; exact h1
          exact h22
        · have h25 : OS Q A B C := «lemma:9.5b» P A B C R Q h1 h24 h6 h3
          exact h25
      exact h27
    · obtain ⟨L, h30⟩ := id h1
      have h34 : CO P C L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P L C by bk))))))
      have h38 : CO P L R := «lemma:collinear4» C P L R (by bk) h29 (by bk)
      have h41 : NE A B := by
        intro h39
        have h40 : CO A B P := Or.inl h39
        exact nc_co_false (show NC A B P by bk) h40
      have h42 : CO B L R := «lemma:collinear4» A B L R (by bk) h3 h41
      have h66 : L = R := by
        have hf : (NE L R) → False := by
          intro h45
          have h46 : CO R P B := «lemma:collinear4» L R P B (by bk) (by bk) h45
          have h53 : R = B := by
            have hf : (NE R B) → False := by
              intro h49
              have h50 : CO B P A := «lemma:collinear4» R B P A (by bk) (by bk) h49
              exact nc_co_false (show NC A B P by bk) (show CO A B P by bk)
            exact Classical.byContradiction hf
          have h55 : NE R A := by have hr := (show NE B A by bk); subst h53; exact hr
          have h58 : CO A L R := «lemma:collinear4» B A L R (by bk) (by bk) (by bk)
          have h60 : CO R P A := «lemma:collinear4» L R P A (by bk) (by bk) h45
          have h63 : CO A P B := «lemma:collinear4» R A P B (by bk) (by bk) h55
          exact nc_co_false (show NC A B P by bk) (show CO A B P by bk)
        exact Classical.byContradiction hf
      have h67 : BE P R C := by have hr := (show BE P L C by bk); subst h66; exact hr
      have h79 : BE C R Q := by
        rcases h4 with h70 | h73 | h76
        · have h71 : BE C R Q := «lemma:3.7b» C R P Q (by bk) h70
          exact h71
        · have h74 : BE C R Q := by have hr := (show BE C R P by bk); subst h73; exact hr
          exact h74
        · have h77 : BE C R Q := «axiom:innertransitivity» C R P Q (by bk) h76
          exact h77
      have h108 : NC A B Q := by
        have hf : (CO A B Q) → False := by
          intro h81
          have h83 : CO B Q R := «lemma:collinear4» A B Q R h81 (by bk) h41
          have h84 : CO R Q P := «lemma:rayimpliescollinear» R Q P h2
          have h88 : CO R B P := «lemma:collinear4» Q R B P (by bk) (by bk) (by bk)
          have h94 : R = B := by
            have hf : (NE R B) → False := by
              intro h90
              have h91 : CO B P A := «lemma:collinear4» R B P A h88 (by bk) h90
              exact nc_co_false (show NC A B P by bk) (show CO A B P by bk)
            exact Classical.byContradiction hf
          have h96 : NE R A := by have hr := (show NE B A by bk); subst h94; exact hr
          have h100 : CO A Q R := «lemma:collinear4» B A Q R (by bk) (by bk) (by bk)
          have h103 : CO R A P := «lemma:collinear4» Q R A P (by bk) (by bk) (by bk)
          have h105 : CO A P B := «lemma:collinear4» R A P B h103 (by bk) h96
          exact nc_co_false (show NC A B P by bk) (show CO A B P by bk)
        exact nc_of_not_co hf
      have h110 : OS Q A B C := ⟨R, (show BE Q R C by bk), h3, h108⟩
      exact h110
  exact h112

end Euclid
