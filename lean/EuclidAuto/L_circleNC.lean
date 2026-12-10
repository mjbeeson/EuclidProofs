import EuclidAuto.Basic
import EuclidAuto.L_centerunique
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_radiusunique
import EuclidAuto.L_trichotomy2
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:circleNC» (F A B C : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : NE A F) (h4 : NE A B) (h5 : NE A C) (h6 : NE B C) :
    NC A B C := by
  have h8 : NE F B := «axiom:nocollapse» F A F B (by bk) h1
  have h9 : NE F C := «axiom:nocollapse» F A F C (by bk) h2
  obtain ⟨K, h10⟩ := «postulate:Euclid3» F A (by bk)
  have h14 : ON A K := ⟨F, A, F, h10, (show EE F A F A by bk), (show NE F A by bk)⟩
  have h15 : ON B K := ⟨F, A, F, h10, (show EE F B F A by bk), (show NE F A by bk)⟩
  have h16 : ON C K := ⟨F, A, F, h10, (show EE F C F A by bk), (show NE F A by bk)⟩
  have h146 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h17
      have h18 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h17
      have h145 : NC A B C := by
        rcases h18 with h20 | h25 | h30 | h35 | h70 | h108
        · have h23 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h21
              exact (show NE A B by bk) h20
            exact nc_of_not_co hf
          exact h23
        · have h28 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h26
              exact (show NE A C by bk) h25
            exact nc_of_not_co hf
          exact h28
        · have h33 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h31
              exact (show NE B C by bk) h30
            exact nc_of_not_co hf
          exact h33
        · have h36 : IC A K := «proposition:III.02» K F F A B C A h10 h15 h16 h35
          obtain ⟨f, p, q, h37⟩ := id h36
          have h40 : f = F := «lemma:centerunique» K f p q F F A (by bk) h10
          have h41 : CI K f p q := (show CI K f p q by bk)
          have h56 : LT f A p q := by
            rcases (show (A = f) ∨ (LT f A p q) by bk) with h45 | h54
            · have h47 : NE A f := by subst h40; exact h3
              have h49 : NE f A := by have hr := (show NE F A by bk); subst h40; exact hr
              have h52 : LT f A p q := by
                have hf : (¬(LT f A p q)) → False := by
                  intro h50
                  exact (show NE A f by bk) h45
                exact Classical.byContradiction hf
              exact h52
            · exact h54
          have h61 : NE p q := by
            intro h57
            obtain ⟨m, h58⟩ := id h56
            exact (show NE p q by bk) h57
          have h62 : EE p q F A := «lemma:radiusunique» p q F A K f F h61 (by bk) h41 (by bk)
          have h64 : LT F A p q := by subst h40; exact h56
          have h65 : LT F A F A := «lemma:lessthancongruence» F A p q F A h64 h62
          have h68 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h66
              have h67 : ¬(LT F A F A) := «lemma:trichotomy2» F A F A h65
              exact h67 h65
            exact nc_of_not_co hf
          exact h68
        · have h71 : IC B K := «proposition:III.02» K F F A A C B h10 h14 h16 h70
          obtain ⟨f, p, q, h72⟩ := id h71
          have h75 : f = F := «lemma:centerunique» K f p q F F A (by bk) h10
          have h76 : CI K f p q := (show CI K f p q by bk)
          have h89 : LT f B p q := by
            rcases (show (B = f) ∨ (LT f B p q) by bk) with h78 | h87
            · have h80 : NE B f := by have hr := (show NE B F by bk); subst h75; exact hr
              have h82 : NE f B := by subst h75; exact h8
              have h85 : LT f B p q := by
                have hf : (¬(LT f B p q)) → False := by
                  intro h83
                  exact (show NE B f by bk) h78
                exact Classical.byContradiction hf
              exact h85
            · exact h87
          have h94 : NE p q := by
            intro h90
            obtain ⟨m, h91⟩ := id h89
            exact (show NE p q by bk) h90
          have h97 : EE p q F A := «lemma:radiusunique» p q F A K f F h94 (by bk) (by bk) (by bk)
          have h99 : EE p q F B := «lemma:congruencetransitive» p q F A F B h97 (by bk)
          have h101 : LT F B p q := by subst h75; exact h89
          have h102 : LT F B F B := «lemma:lessthancongruence» F B p q F B h101 h99
          have h105 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h103
              have h104 : ¬(LT F B F B) := «lemma:trichotomy2» F B F B h102
              exact h104 h102
            exact nc_of_not_co hf
          exact h105
        · have h109 : IC C K := «proposition:III.02» K F F A A B C h10 h14 h15 h108
          obtain ⟨f, p, q, h110⟩ := id h109
          have h113 : f = F := «lemma:centerunique» K f p q F F A (by bk) h10
          have h114 : CI K f p q := (show CI K f p q by bk)
          have h127 : LT f C p q := by
            rcases (show (C = f) ∨ (LT f C p q) by bk) with h116 | h125
            · have h118 : NE C f := by have hr := (show NE C F by bk); subst h113; exact hr
              have h120 : NE f C := by subst h113; exact h9
              have h123 : LT f C p q := by
                have hf : (¬(LT f C p q)) → False := by
                  intro h121
                  exact (show NE C f by bk) h116
                exact Classical.byContradiction hf
              exact h123
            · exact h125
          have h132 : NE p q := by
            intro h128
            obtain ⟨m, h129⟩ := id h127
            exact (show NE p q by bk) h128
          have h135 : EE p q F A := «lemma:radiusunique» p q F A K f F h132 (by bk) (by bk) (by bk)
          have h137 : EE p q F C := «lemma:congruencetransitive» p q F A F C h135 (by bk)
          have h139 : LT F C p q := by subst h113; exact h127
          have h140 : LT F C F C := «lemma:lessthancongruence» F C p q F C h139 h137
          have h143 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h141
              have h142 : ¬(LT F C F C) := «lemma:trichotomy2» F C F C h140
              exact h142 h140
            exact nc_of_not_co hf
          exact h143
      exact nc_co_false h145 h17
    exact nc_of_not_co hf
  exact h146

end Euclid
