import EuclidAuto.Basic
import EuclidAuto.L_3_7a
import EuclidAuto.L_collinearchord
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_midpointunique
import EuclidAuto.L_oncircle
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_trichotomy2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper2» (J E D G H A F : 𝕄) (h1 : CI J E E D) (h2 : NE E G) (h3 : ON G J) (h4 : ON H J) (h5 : NE G H) (h6 : BE A E D) (h7 : ON A J) (h8 : BE A E F) (h9 : EE F G F H) :
    ¬((CO A D G) ∧ (CO A D H)) := by
  have h12 : ON D J := ⟨E, D, E, h1, (show EE E D E D by bk), (show NE E D by bk)⟩
  have h162 : ¬((CO A D G) ∧ (CO A D H)) := by
    intro h14
    have h17 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h7
    have h18 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h3
    have h20 : MI A E D := ⟨h6, (show EE A E E D by bk)⟩
    have h22 : (G = A) ∨ (G = D) := «lemma:collinearchord» J E E D A D G h1 (by bk) h7 h12 h3 (by bk) (by bk)
    have h23 : (H = A) ∨ (H = D) := «lemma:collinearchord» J E E D A D H h1 (by bk) h7 h12 h4 (by bk) (by bk)
    have h161 : ¬((CO A D G) ∧ (CO A D H)) := by
      rcases h22 with h25 | h92
      · have h90 : ¬((CO A D G) ∧ (CO A D H)) := by
          rcases h23 with h28 | h34
          · have h29 : H = G := by subst h25; exact h28
            have h32 : ¬((CO A D G) ∧ (CO A D H)) := by
              intro h30
              exact (show NE H G by bk) h29
            exact h32
          · have h41 : (BE E F D) ∨ (F = D) ∨ (BE E D F) := by
              have hf : (¬((BE E F D) ∨ (F = D) ∨ (BE E D F))) → False := by
                intro h35
                have h36 : (¬(BE E F D)) ∧ (NE F D) ∧ (¬(BE E D F)) := ⟨fun h => h35 (Or.inl h), fun h => h35 (Or.inr (Or.inl h)), fun h => h35 (Or.inr (Or.inr (h)))⟩
                have h40 : F = D := «lemma:outerconnectivity» A E F D h8 h6 (by bk) (by bk)
                exact (show NE F D by bk) h40
              exact Classical.byContradiction hf
            have h88 : ¬((CO A D G) ∧ (CO A D H)) := by
              rcases h41 with h43 | h59 | h71
              · have h52 : ¬(EE A F D F) := by
                  intro h44
                  have h48 : BE A F D := «lemma:3.7a» A E F D h8 (by bk)
                  have h49 : MI A F D := ⟨h48, (show EE A F F D by bk)⟩
                  have h50 : E = F := «lemma:midpointunique» A E D F h20 h49
                  exact (show NE E F by bk) h50
                have h53 : ¬(EE G F D F) := by subst h25; exact h52
                have h54 : ¬(EE G F H F) := by subst h34; exact h53
                have h57 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h55
                  exact h54 (show EE G F H F by bk)
                exact h57
              · have h61 : EE F A F H := by subst h25; exact h9
                have h62 : EE F A F D := by subst h34; exact h61
                have h63 : EE D A D D := by subst h59; exact h62
                have h66 : NE D D := «axiom:nocollapse» D A D D (by bk) h63
                have h69 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h67
                  exact h66 (show D = D by bk)
                exact h69
              · have h75 : LT F D F E := ⟨D, (show BE F D E by bk), (show EE F D F D by bk)⟩
                have h76 : LT F H F E := by subst h34; exact h75
                have h79 : LT F E F A := ⟨E, (show BE F E A by bk), (show EE F E F E by bk)⟩
                have h80 : LT F E F G := by subst h25; exact h79
                have h81 : LT F H F G := «lemma:lessthantransitive» F H F E F G h76 h80
                have h83 : LT F H F H := «lemma:lessthancongruence» F H F G F H h81 (by bk)
                have h86 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h84
                  have h85 : ¬(LT F H F H) := «lemma:trichotomy2» F H F H h83
                  exact h85 h83
                exact h86
            exact h88
        exact h90
      · have h159 : ¬((CO A D G) ∧ (CO A D H)) := by
          rcases h23 with h95 | h153
          · have h102 : (BE E F D) ∨ (F = D) ∨ (BE E D F) := by
              have hf : (¬((BE E F D) ∨ (F = D) ∨ (BE E D F))) → False := by
                intro h96
                have h97 : (¬(BE E F D)) ∧ (NE F D) ∧ (¬(BE E D F)) := ⟨fun h => h96 (Or.inl h), fun h => h96 (Or.inr (Or.inl h)), fun h => h96 (Or.inr (Or.inr (h)))⟩
                have h101 : F = D := «lemma:outerconnectivity» A E F D h8 h6 (by bk) (by bk)
                exact (show NE F D by bk) h101
              exact Classical.byContradiction hf
            have h151 : ¬((CO A D G) ∧ (CO A D H)) := by
              rcases h102 with h104 | h121 | h133
              · have h113 : ¬(EE A F D F) := by
                  intro h105
                  have h109 : BE A F D := «lemma:3.7a» A E F D h8 (by bk)
                  have h110 : MI A F D := ⟨h109, (show EE A F F D by bk)⟩
                  have h111 : E = F := «lemma:midpointunique» A E D F h20 h110
                  exact (show NE E F by bk) h111
                have h114 : ¬(EE H F D F) := by subst h95; exact h113
                have h115 : ¬(EE H F G F) := by subst h92; exact h114
                have h119 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h116
                  exact h115 (show EE H F G F by bk)
                exact h119
              · have h123 : EE F A F G := by have hr := (show EE F H F G by bk); subst h95; exact hr
                have h124 : EE F A F D := by subst h92; exact h123
                have h125 : EE D A D D := by subst h121; exact h124
                have h128 : NE D D := «axiom:nocollapse» D A D D (by bk) h125
                have h131 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h129
                  exact h128 (show D = D by bk)
                exact h131
              · have h137 : LT F D F E := ⟨D, (show BE F D E by bk), (show EE F D F D by bk)⟩
                have h138 : LT F G F E := by subst h92; exact h137
                have h141 : LT F E F A := ⟨E, (show BE F E A by bk), (show EE F E F E by bk)⟩
                have h142 : LT F E F H := by subst h95; exact h141
                have h143 : LT F G F H := «lemma:lessthantransitive» F G F E F H h138 h142
                have h146 : LT F G F G := «lemma:lessthancongruence» F G F H F G h143 (by bk)
                have h149 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h147
                  have h148 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h146
                  exact h148 h146
                exact h149
            exact h151
          · have h154 : H = G := by subst h92; exact h153
            have h157 : ¬((CO A D G) ∧ (CO A D H)) := by
              intro h155
              exact (show NE H G by bk) h154
            exact h157
        exact h159
    exact h161 h14
  exact h162

end Euclid
