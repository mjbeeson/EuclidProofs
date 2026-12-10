import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_centerunique
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_radiusunique
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_02

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:circleNC» (F A B C : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : NE A F) (h4 : NE A B) (h5 : NE A C) (h6 : NE B C) :
    NC A B C := by
  have h7 : NE F A := «lemma:inequalitysymmetric» A F h3
  have h8 : NE F B := «axiom:nocollapse» F A F B h7 h1
  have h9 : NE F C := «axiom:nocollapse» F A F C h7 h2
  obtain ⟨K, h10⟩ := «postulate:Euclid3» F A h7
  have h11 : EE F A F A := «cn:congruencereflexive» F A
  have h12 : EE F B F A := «lemma:congruencesymmetric» F A F B h1
  have h13 : EE F C F A := «lemma:congruencesymmetric» F A F C h2
  have h14 : ON A K := ⟨F, A, F, h10, h11, h7⟩
  have h15 : ON B K := ⟨F, A, F, h10, h12, h7⟩
  have h16 : ON C K := ⟨F, A, F, h10, h13, h7⟩
  have h146 : NC A B C := by
    have hf : (CO A B C) → False := by
      intro h17
      have h18 : (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B) := h17
      have h145 : NC A B C := by
        rcases h18 with h20 | h25 | h30 | h35 | h70 | h108
        · have h23 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h21
              have h22 : NE A B := h4
              exact h22 h20
            exact nc_of_not_co hf
          exact h23
        · have h28 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h26
              have h27 : NE A C := h5
              exact h27 h25
            exact nc_of_not_co hf
          exact h28
        · have h33 : NC A B C := by
            have hf : (CO A B C) → False := by
              intro h31
              have h32 : NE B C := h6
              exact h32 h30
            exact nc_of_not_co hf
          exact h33
        · have h36 : IC A K := «proposition:III.02» K F F A B C A h10 h15 h16 h35
          obtain ⟨f, p, q, h37⟩ := id h36
          have h38 : CI K f p q := h37.1
          have h39 : (A = f) ∨ (LT f A p q) := h37.2
          have h40 : f = F := «lemma:centerunique» K f p q F F A h38 h10
          have h41 : CI K f p q := h38
          have h42 : CI K F F A := h10
          have h43 : NE F A := h7
          have h56 : LT f A p q := by
            rcases h39 with h45 | h54
            · have h46 : NE A F := «lemma:inequalitysymmetric» F A h43
              have h47 : NE A f := by subst h40; exact h3
              have h48 : NE f A := «lemma:inequalitysymmetric» A f h47
              have h49 : NE f A := by subst h40; exact h7
              have h52 : LT f A p q := by
                have hf : (¬(LT f A p q)) → False := by
                  intro h50
                  have h51 : NE A f := h47
                  exact h51 h45
                exact Classical.byContradiction hf
              exact h52
            · exact h54
          have h61 : NE p q := by
            intro h57
            obtain ⟨m, h58⟩ := id h56
            have h59 : BE p m q := h58.1
            have h60 : NE p q := («lemma:betweennotequal» p m q h59).2.2
            exact h60 h57
          have h62 : EE p q F A := «lemma:radiusunique» p q F A K f F h61 h43 h41 h42
          have h63 : NE A F := h3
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
          have h73 : CI K f p q := h72.1
          have h74 : (B = f) ∨ (LT f B p q) := h72.2
          have h75 : f = F := «lemma:centerunique» K f p q F F A h73 h10
          have h76 : CI K f p q := h73
          have h89 : LT f B p q := by
            rcases h74 with h78 | h87
            · have h79 : NE B F := «lemma:inequalitysymmetric» F B h8
              have h80 : NE B f := by subst h75; exact h79
              have h81 : NE f B := «lemma:inequalitysymmetric» B f h80
              have h82 : NE f B := by subst h75; exact h8
              have h85 : LT f B p q := by
                have hf : (¬(LT f B p q)) → False := by
                  intro h83
                  have h84 : NE B f := h80
                  exact h84 h78
                exact Classical.byContradiction hf
              exact h85
            · exact h87
          have h94 : NE p q := by
            intro h90
            obtain ⟨m, h91⟩ := id h89
            have h92 : BE p m q := h91.1
            have h93 : NE p q := («lemma:betweennotequal» p m q h92).2.2
            exact h93 h90
          have h95 : CI K f p q := h72.1
          have h96 : CI K F F A := h10
          have h97 : EE p q F A := «lemma:radiusunique» p q F A K f F h94 h7 h95 h96
          have h98 : EE F A F B := h1
          have h99 : EE p q F B := «lemma:congruencetransitive» p q F A F B h97 h98
          have h100 : NE B F := «lemma:inequalitysymmetric» F B h8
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
          have h111 : CI K f p q := h110.1
          have h112 : (C = f) ∨ (LT f C p q) := h110.2
          have h113 : f = F := «lemma:centerunique» K f p q F F A h111 h10
          have h114 : CI K f p q := h111
          have h127 : LT f C p q := by
            rcases h112 with h116 | h125
            · have h117 : NE C F := «lemma:inequalitysymmetric» F C h9
              have h118 : NE C f := by subst h113; exact h117
              have h119 : NE f C := «lemma:inequalitysymmetric» C f h118
              have h120 : NE f C := by subst h113; exact h9
              have h123 : LT f C p q := by
                have hf : (¬(LT f C p q)) → False := by
                  intro h121
                  have h122 : NE C f := h118
                  exact h122 h116
                exact Classical.byContradiction hf
              exact h123
            · exact h125
          have h132 : NE p q := by
            intro h128
            obtain ⟨m, h129⟩ := id h127
            have h130 : BE p m q := h129.1
            have h131 : NE p q := («lemma:betweennotequal» p m q h130).2.2
            exact h131 h128
          have h133 : CI K f p q := h110.1
          have h134 : CI K F F A := h10
          have h135 : EE p q F A := «lemma:radiusunique» p q F A K f F h132 h7 h133 h134
          have h136 : EE F A F C := h2
          have h137 : EE p q F C := «lemma:congruencetransitive» p q F A F C h135 h136
          have h138 : NE C F := «lemma:inequalitysymmetric» F C h9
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
