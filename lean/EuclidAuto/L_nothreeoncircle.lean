import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_insidecircle
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_oncircle
import EuclidAuto.L_trichotomy2
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:nothreeoncircle» (J F P Q A B C : 𝕄) (h1 : CI J F P Q) (h2 : NE P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : CO C A B) (h7 : NE A B) (h8 : NE A C) :
    B = C := by
  have h9 : EE F A P Q := «lemma:oncircle» J F P Q A h1 h2 h3
  have h10 : EE F B P Q := «lemma:oncircle» J F P Q B h1 h2 h4
  have h11 : EE F C P Q := «lemma:oncircle» J F P Q C h1 h2 h5
  have h14 : EE F A F B := «lemma:congruencetransitive» F A P Q F B h9 (by bk)
  have h16 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h9 (by bk)
  have h36 : ¬(BE A B C) := by
    intro h17
    have h18 : IC B J := «proposition:III.02» J F P Q A C B h1 h3 h5 h17
    have h19 : (B = F) ∨ (LT F B P Q) := «lemma:insidecircle» J F P Q B h1 h2 h18
    have h35 : ¬(BE A B C) := by
      rcases h19 with h21 | h28
      · have h22 : ON F J := by subst h21; exact h4
        have h23 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h4
        have h26 : ¬(BE A B C) := by
          intro h24
          exact (show NE B F by bk) h21
        exact h26
      · have h30 : LT P Q P Q := «lemma:lessthancongruence2» F B P Q P Q h28 (by bk)
        have h33 : ¬(BE A B C) := by
          intro h31
          have h32 : ¬(LT P Q P Q) := «lemma:trichotomy2» P Q P Q h30
          exact h32 h30
        exact h33
    exact h35 h17
  have h57 : ¬(BE B A C) := by
    intro h38
    have h39 : IC A J := «proposition:III.02» J F P Q B C A h1 h4 h5 h38
    have h40 : (A = F) ∨ (LT F A P Q) := «lemma:insidecircle» J F P Q A h1 h2 h39
    have h56 : ¬(BE B A C) := by
      rcases h40 with h42 | h49
      · have h43 : ON F J := by subst h42; exact h3
        have h44 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h3
        have h47 : ¬(BE B A C) := by
          intro h45
          exact (show NE A F by bk) h42
        exact h47
      · have h51 : LT P Q P Q := «lemma:lessthancongruence2» F A P Q P Q h49 (by bk)
        have h54 : ¬(BE B A C) := by
          intro h52
          have h53 : ¬(LT P Q P Q) := «lemma:trichotomy2» P Q P Q h51
          exact h53 h51
        exact h54
    exact h56 h38
  have h78 : ¬(BE A C B) := by
    intro h59
    have h60 : IC C J := «proposition:III.02» J F P Q A B C h1 h3 h4 h59
    have h61 : (C = F) ∨ (LT F C P Q) := «lemma:insidecircle» J F P Q C h1 h2 h60
    have h77 : ¬(BE A C B) := by
      rcases h61 with h63 | h70
      · have h64 : ON F J := by subst h63; exact h5
        have h65 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h5
        have h68 : ¬(BE A C B) := by
          intro h66
          exact (show NE C F by bk) h63
        exact h68
      · have h72 : LT P Q P Q := «lemma:lessthancongruence2» F C P Q P Q h70 (by bk)
        have h75 : ¬(BE A C B) := by
          intro h73
          have h74 : ¬(LT P Q P Q) := «lemma:trichotomy2» P Q P Q h72
          exact h74 h72
        exact h75
    exact h77 h59
  have h81 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := (show CO A B C by bk)
  have h110 : B = C := by
    rcases h81 with h83 | h88 | h93 | h95 | h100 | h105
    · have h86 : B = C := by
        have hf : (NE B C) → False := by
          intro h84
          exact (show NE A B by bk) h83
        exact Classical.byContradiction hf
      exact h86
    · have h91 : B = C := by
        have hf : (NE B C) → False := by
          intro h89
          exact (show NE A C by bk) h88
        exact Classical.byContradiction hf
      exact h91
    · exact h93
    · have h98 : B = C := by
        have hf : (NE B C) → False := by
          intro h96
          exact (show ¬(BE B A C) by bk) h95
        exact Classical.byContradiction hf
      exact h98
    · have h103 : B = C := by
        have hf : (NE B C) → False := by
          intro h101
          exact (show ¬(BE A B C) by bk) h100
        exact Classical.byContradiction hf
      exact h103
    · have h108 : B = C := by
        have hf : (NE B C) → False := by
          intro h106
          exact (show ¬(BE A C B) by bk) h105
        exact Classical.byContradiction hf
      exact h108
  exact h110

end Euclid
