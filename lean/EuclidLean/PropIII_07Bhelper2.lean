import EuclidLean.Basic
import EuclidLean.L_3_7a
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearchord
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthantransitive
import EuclidLean.L_midpointunique
import EuclidLean.L_oncircle
import EuclidLean.L_outerconnectivity
import EuclidLean.L_trichotomy2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper2» (J E D G H A F : 𝕄) (h1 : CI J E E D) (h2 : NE E G) (h3 : ON G J) (h4 : ON H J) (h5 : NE G H) (h6 : BE A E D) (h7 : ON A J) (h8 : BE A E F) (h9 : EE F G F H) :
    ¬((CO A D G) ∧ (CO A D H)) := by
  have h10 : EE E D E D := «cn:congruencereflexive» E D
  have h11 : NE E D := («lemma:betweennotequal» A E D h6).1
  have h12 : ON D J := ⟨E, D, E, h1, h10, h11⟩
  have h13 : NE A D := («lemma:betweennotequal» A E D h6).2.2
  have h162 : ¬((CO A D G) ∧ (CO A D H)) := by
    intro h14
    have h15 : CO A D G := h14.1
    have h16 : CO A D H := h14.2
    have h17 : EE E A E D := «lemma:oncircle» J E E D A h1 h11 h7
    have h18 : EE E G E D := «lemma:oncircle» J E E D G h1 h11 h3
    have h19 : EE A E E D := («lemma:congruenceflip» E A E D h17).2.1
    have h20 : MI A E D := ⟨h6, h19⟩
    have h22 : (G = A) ∨ (G = D) := «lemma:collinearchord» J E E D A D G h1 h11 h7 h12 h3 h13 h15
    have h23 : (H = A) ∨ (H = D) := «lemma:collinearchord» J E E D A D H h1 h11 h7 h12 h4 h13 h16
    have h161 : ¬((CO A D G) ∧ (CO A D H)) := by
      rcases h22 with h25 | h92
      · have h26 : A = G := «lemma:equalitysymmetric» G A h25
        have h90 : ¬((CO A D G) ∧ (CO A D H)) := by
          rcases h23 with h28 | h34
          · have h29 : H = G := by subst h25; exact h28
            have h32 : ¬((CO A D G) ∧ (CO A D H)) := by
              intro h30
              have h31 : NE H G := «lemma:inequalitysymmetric» G H h5
              exact h31 h29
            exact h32
          · have h41 : (BE E F D) ∨ (F = D) ∨ (BE E D F) := by
              have hf : (¬((BE E F D) ∨ (F = D) ∨ (BE E D F))) → False := by
                intro h35
                have h36 : (¬(BE E F D)) ∧ (NE F D) ∧ (¬(BE E D F)) := ⟨fun h => h35 (Or.inl h), fun h => h35 (Or.inr (Or.inl h)), fun h => h35 (Or.inr (Or.inr (h)))⟩
                have h37 : ¬(BE E F D) := h36.1
                have h38 : NE F D := h36.2.1
                have h39 : ¬(BE E D F) := h36.2.2
                have h40 : F = D := «lemma:outerconnectivity» A E F D h8 h6 h37 h39
                exact h38 h40
              exact Classical.byContradiction hf
            have h88 : ¬((CO A D G) ∧ (CO A D H)) := by
              rcases h41 with h43 | h59 | h71
              · have h52 : ¬(EE A F D F) := by
                  intro h44
                  have h45 : EE A F F D := («lemma:congruenceflip» A F D F h44).2.2
                  have h46 : BE A E D := h6
                  have h47 : BE E F D := h43
                  have h48 : BE A F D := «lemma:3.7a» A E F D h8 h47
                  have h49 : MI A F D := ⟨h48, h45⟩
                  have h50 : E = F := «lemma:midpointunique» A E D F h20 h49
                  have h51 : NE E F := («lemma:betweennotequal» A E F h8).1
                  exact h51 h50
                have h53 : ¬(EE G F D F) := by subst h25; exact h52
                have h54 : ¬(EE G F H F) := by subst h34; exact h53
                have h57 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h55
                  have h56 : EE G F H F := («lemma:congruenceflip» F G F H h9).1
                  exact h54 h56
                exact h57
              · have h60 : EE F G F H := h9
                have h61 : EE F A F H := by subst h25; exact h9
                have h62 : EE F A F D := by subst h34; exact h61
                have h63 : EE D A D D := by subst h59; exact h62
                have h64 : NE A D := («lemma:betweennotequal» A E D h6).2.2
                have h65 : NE D A := «lemma:inequalitysymmetric» A D h64
                have h66 : NE D D := «axiom:nocollapse» D A D D h65 h63
                have h69 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h67
                  have h68 : D = D := «cn:equalityreflexive» D
                  exact h66 h68
                exact h69
              · have h73 : BE F D E := «axiom:betweennesssymmetry» E D F h71
                have h74 : EE F D F D := «cn:congruencereflexive» F D
                have h75 : LT F D F E := ⟨D, h73, h74⟩
                have h76 : LT F H F E := by subst h34; exact h75
                have h77 : BE F E A := «axiom:betweennesssymmetry» A E F h8
                have h78 : EE F E F E := «cn:congruencereflexive» F E
                have h79 : LT F E F A := ⟨E, h77, h78⟩
                have h80 : LT F E F G := by subst h25; exact h79
                have h81 : LT F H F G := «lemma:lessthantransitive» F H F E F G h76 h80
                have h82 : EE F G F H := h9
                have h83 : LT F H F H := «lemma:lessthancongruence» F H F G F H h81 h82
                have h86 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h84
                  have h85 : ¬(LT F H F H) := «lemma:trichotomy2» F H F H h83
                  exact h85 h83
                exact h86
            exact h88
        exact h90
      · have h93 : D = G := «lemma:equalitysymmetric» G D h92
        have h159 : ¬((CO A D G) ∧ (CO A D H)) := by
          rcases h23 with h95 | h153
          · have h102 : (BE E F D) ∨ (F = D) ∨ (BE E D F) := by
              have hf : (¬((BE E F D) ∨ (F = D) ∨ (BE E D F))) → False := by
                intro h96
                have h97 : (¬(BE E F D)) ∧ (NE F D) ∧ (¬(BE E D F)) := ⟨fun h => h96 (Or.inl h), fun h => h96 (Or.inr (Or.inl h)), fun h => h96 (Or.inr (Or.inr (h)))⟩
                have h98 : ¬(BE E F D) := h97.1
                have h99 : NE F D := h97.2.1
                have h100 : ¬(BE E D F) := h97.2.2
                have h101 : F = D := «lemma:outerconnectivity» A E F D h8 h6 h98 h100
                exact h99 h101
              exact Classical.byContradiction hf
            have h151 : ¬((CO A D G) ∧ (CO A D H)) := by
              rcases h102 with h104 | h121 | h133
              · have h113 : ¬(EE A F D F) := by
                  intro h105
                  have h106 : EE A F F D := («lemma:congruenceflip» A F D F h105).2.2
                  have h107 : BE A E D := h6
                  have h108 : BE E F D := h104
                  have h109 : BE A F D := «lemma:3.7a» A E F D h8 h108
                  have h110 : MI A F D := ⟨h109, h106⟩
                  have h111 : E = F := «lemma:midpointunique» A E D F h20 h110
                  have h112 : NE E F := («lemma:betweennotequal» A E F h8).1
                  exact h112 h111
                have h114 : ¬(EE H F D F) := by subst h95; exact h113
                have h115 : ¬(EE H F G F) := by subst h92; exact h114
                have h119 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h116
                  have h117 : EE G F H F := («lemma:congruenceflip» F G F H h9).1
                  have h118 : EE H F G F := «lemma:congruencesymmetric» G F H F h117
                  exact h115 h118
                exact h119
              · have h122 : EE F H F G := «lemma:congruencesymmetric» F G F H h9
                have h123 : EE F A F G := by subst h95; exact h122
                have h124 : EE F A F D := by subst h92; exact h123
                have h125 : EE D A D D := by subst h121; exact h124
                have h126 : NE A D := («lemma:betweennotequal» A E D h6).2.2
                have h127 : NE D A := «lemma:inequalitysymmetric» A D h126
                have h128 : NE D D := «axiom:nocollapse» D A D D h127 h125
                have h131 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h129
                  have h130 : D = D := «cn:equalityreflexive» D
                  exact h128 h130
                exact h131
              · have h135 : BE F D E := «axiom:betweennesssymmetry» E D F h133
                have h136 : EE F D F D := «cn:congruencereflexive» F D
                have h137 : LT F D F E := ⟨D, h135, h136⟩
                have h138 : LT F G F E := by subst h92; exact h137
                have h139 : BE F E A := «axiom:betweennesssymmetry» A E F h8
                have h140 : EE F E F E := «cn:congruencereflexive» F E
                have h141 : LT F E F A := ⟨E, h139, h140⟩
                have h142 : LT F E F H := by subst h95; exact h141
                have h143 : LT F G F H := «lemma:lessthantransitive» F G F E F H h138 h142
                have h144 : EE F G F H := h9
                have h145 : EE F H F G := «lemma:congruencesymmetric» F G F H h144
                have h146 : LT F G F G := «lemma:lessthancongruence» F G F H F G h143 h145
                have h149 : ¬((CO A D G) ∧ (CO A D H)) := by
                  intro h147
                  have h148 : ¬(LT F G F G) := «lemma:trichotomy2» F G F G h146
                  exact h148 h146
                exact h149
            exact h151
          · have h154 : H = G := by subst h92; exact h153
            have h157 : ¬((CO A D G) ∧ (CO A D H)) := by
              intro h155
              have h156 : NE H G := «lemma:inequalitysymmetric» G H h5
              exact h156 h154
            exact h157
        exact h159
    exact h161 h14
  exact h162

end Euclid
