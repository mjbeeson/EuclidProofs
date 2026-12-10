import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_doublereverse
import EuclidAuto.L_midpointunique
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:rightangleNC» (A B C : 𝕄) (h1 : RR A B C) :
    NC A B C := by
  obtain ⟨D, h2⟩ := id h1
  have h8 : MI A B D := ⟨(show BE A B D by bk), (show EE A B B D by bk)⟩
  have h13 : ¬(BE A C D) := by
    intro h9
    have h11 : MI A C D := ⟨h9, (show EE A C C D by bk)⟩
    have h12 : B = C := «lemma:midpointunique» A B D C h8 h11
    exact (show NE B C by bk) h12
  have h27 : NE C A := by
    intro h15
    have h17 : EE C C D C := by have hr := (show EE A C D C by bk); subst h15; exact hr
    have h22 : D = C := by
      have hf : (NE D C) → False := by
        intro h19
        have h20 : NE C C := «axiom:nocollapse» D C C C h19 (by bk)
        exact h20 (show C = C by bk)
      exact Classical.byContradiction hf
    have h24 : D = A := «cn:equalitytransitive» D C A h22 (by bk)
    exact (show NE A D by bk) (show A = D by bk)
  have h36 : NE C D := by
    intro h28
    have h30 : EE A C D D := by have hr := (show EE A C D C by bk); subst h28; exact hr
    have h34 : A = C := by
      have hf : (NE A C) → False := by
        intro h31
        have h32 : NE D D := «axiom:nocollapse» A C D D h31 h30
        exact h32 (show D = D by bk)
      exact Classical.byContradiction hf
    exact h27 (show C = A by bk)
  have h40 : ¬(BE C A D) := by
    intro h37
    have h39 : ¬(EE C A C D) := «lemma:partnotequalwhole» C A D h37
    exact h39 (show EE C A C D by bk)
  have h45 : ¬(BE A D C) := by
    intro h41
    have h43 : EE C D C A := («lemma:doublereverse» A C D C (by bk)).1
    have h44 : ¬(EE C D C A) := «lemma:partnotequalwhole» C D A (by bk)
    exact h44 h43
  have h85 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h46
      have h47 : CO A B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B D by bk)))))
      have h51 : CO A C D := «lemma:collinear4» B A C D (by bk) (by bk) (by bk)
      have h52 : (A = C) ∨ (A = D) ∨ (C = D) ∨ (BE C A D) ∨ (BE A C D) ∨ (BE A D C) := h51
      have h84 : NC A B C := by
        rcases h52 with h54 | h59 | h64 | h69 | h74 | h79
        · have h57 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h55
              exact (show NE A C by bk) h54
            exact nc_of_not_co hf
          exact h57
        · have h62 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h60
              exact (show NE A D by bk) h59
            exact nc_of_not_co hf
          exact h62
        · have h67 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h65
              exact (show NE C D by bk) h64
            exact nc_of_not_co hf
          exact h67
        · have h72 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h70
              exact (show ¬(BE C A D) by bk) h69
            exact nc_of_not_co hf
          exact h72
        · have h77 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h75
              exact (show ¬(BE A C D) by bk) h74
            exact nc_of_not_co hf
          exact h77
        · have h82 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h80
              exact (show ¬(BE A D C) by bk) h79
            exact nc_of_not_co hf
          exact h82
      exact nc_co_false h84 h46
    exact nc_of_not_co hf
  exact h85

end Euclid
