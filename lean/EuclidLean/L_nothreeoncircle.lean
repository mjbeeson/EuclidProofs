import EuclidLean.Basic
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insidecircle
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_oncircle
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:nothreeoncircle» (J F P Q A B C : 𝕄) (h1 : CI J F P Q) (h2 : NE P Q) (h3 : ON A J) (h4 : ON B J) (h5 : ON C J) (h6 : CO C A B) (h7 : NE A B) (h8 : NE A C) :
    B = C := by
  have h9 : EE F A P Q := «lemma:oncircle» J F P Q A h1 h2 h3
  have h10 : EE F B P Q := «lemma:oncircle» J F P Q B h1 h2 h4
  have h11 : EE F C P Q := «lemma:oncircle» J F P Q C h1 h2 h5
  have h12 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h10
  have h13 : EE P Q F C := «lemma:congruencesymmetric» F C P Q h11
  have h14 : EE F A F B := «lemma:congruencetransitive» F A P Q F B h9 h12
  have h15 : EE F B F A := «lemma:congruencesymmetric» F A F B h14
  have h16 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h9 h13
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
          have h25 : NE B F := «lemma:inequalitysymmetric» F B h23
          exact h25 h21
        exact h26
      · have h29 : EE F B P Q := h10
        have h30 : LT P Q P Q := «lemma:lessthancongruence2» F B P Q P Q h28 h29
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
          have h46 : NE A F := «lemma:inequalitysymmetric» F A h44
          exact h46 h42
        exact h47
      · have h50 : EE F A P Q := h9
        have h51 : LT P Q P Q := «lemma:lessthancongruence2» F A P Q P Q h49 h50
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
          have h67 : NE C F := «lemma:inequalitysymmetric» F C h65
          exact h67 h63
        exact h68
      · have h71 : EE F C P Q := h11
        have h72 : LT P Q P Q := «lemma:lessthancongruence2» F C P Q P Q h70 h71
        have h75 : ¬(BE A C B) := by
          intro h73
          have h74 : ¬(LT P Q P Q) := «lemma:trichotomy2» P Q P Q h72
          exact h74 h72
        exact h75
    exact h77 h59
  have h80 : CO A B C := («lemma:collinearorder» C A B h6).2.1
  have h81 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h80
  have h110 : B = C := by
    rcases h81 with h83 | h88 | h93 | h95 | h100 | h105
    · have h86 : B = C := by
        have hf : (NE B C) → False := by
          intro h84
          have h85 : NE A B := h7
          exact h85 h83
        exact Classical.byContradiction hf
      exact h86
    · have h91 : B = C := by
        have hf : (NE B C) → False := by
          intro h89
          have h90 : NE A C := h8
          exact h90 h88
        exact Classical.byContradiction hf
      exact h91
    · exact h93
    · have h98 : B = C := by
        have hf : (NE B C) → False := by
          intro h96
          have h97 : ¬(BE B A C) := h57
          exact h97 h95
        exact Classical.byContradiction hf
      exact h98
    · have h103 : B = C := by
        have hf : (NE B C) → False := by
          intro h101
          have h102 : ¬(BE A B C) := h36
          exact h102 h100
        exact Classical.byContradiction hf
      exact h103
    · have h108 : B = C := by
        have hf : (NE B C) → False := by
          intro h106
          have h107 : ¬(BE A C B) := h78
          exact h107 h105
        exact Classical.byContradiction hf
      exact h108
  exact h110

end Euclid
