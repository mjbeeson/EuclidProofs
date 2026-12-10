import EuclidLean.Basic
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_localextension
import EuclidLean.L_ray1
import EuclidLean.L_together
import EuclidLean.L_togethersplit
import EuclidLean.L_togethersubtract
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.13C» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : NE F G) (h4 : CT J K A) :
    (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
  have h5 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h4
  have h6 : ON A J := h5.1
  have h7 : ON A K := h5.2.1
  have h8 : ¬(CC J K) := h5.2.2.1
  have h9 : ¬(CC K J) := h5.2.2.2
  have h10 : CT K J A := ⟨h7, h6, h9, h8⟩
  have h11 : NE G F := «lemma:inequalitysymmetric» F G h3
  have h12 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h6
  have h13 : NE G A := «lemma:centernotoncircle» K G R S A h2 h7
  have h14 : NE A G := «lemma:inequalitysymmetric» G A h13
  have h15 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h6
  have h16 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 h7
  have h17 : NE P Q := «axiom:nocollapse» F A P Q h12 h15
  have h18 : NE R S := «axiom:nocollapse» G A R S h13 h16
  obtain ⟨D, h19⟩ := «lemma:layoff» G F G A h11 h13
  have h20 : RA G F D := h19.1
  have h21 : EE G D G A := h19.2
  have h22 : EE G D R S := «lemma:congruencetransitive» G D G A R S h21 h16
  have h23 : ON D K := ⟨R, S, G, h2, h22, h18⟩
  have h24 : (BE G D F) ∨ (F = D) ∨ (BE G F D) := «lemma:ray1» G F D h20
  obtain ⟨U, h25⟩ := «lemma:layoff» F G F A h3 h12
  have h26 : RA F G U := h25.1
  have h27 : EE F U F A := h25.2
  have h28 : EE F U P Q := «lemma:congruencetransitive» F U F A P Q h27 h15
  have h29 : ON U J := ⟨P, Q, F, h1, h28, h17⟩
  have h30 : (BE F U G) ∨ (G = U) ∨ (BE F G U) := «lemma:ray1» F G U h26
  have h177 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
    have hor : (BE F A G) ∨ (¬(BE F A G)) := Classical.byCases (fun h : BE F A G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h32 | h39
    · have h33 : OC G J := ⟨A, F, P, Q, h1, h32, h15⟩
      have h34 : BE G A F := «axiom:betweennesssymmetry» F A G h32
      have h35 : OC F K := ⟨A, G, R, S, h2, h34, h16⟩
      have h36 : TX J K A := ⟨F, P, Q, G, R, S, h4, h1, h2, h35, h33⟩
      have h37 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := Or.inr (Or.inr (h36))
      exact h37
    · have h175 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
        have hor : (BE F G A) ∨ (¬(BE F G A)) := Classical.byCases (fun h : BE F G A => Or.inl h) (fun h => Or.inr h)
        rcases hor with h41 | h80
        · have h76 : IC D J := by
            rcases h24 with h43 | h53 | h57
            · have h44 : BE F D G := «axiom:betweennesssymmetry» G D F h43
              have h45 : EE F D F D := «cn:congruencereflexive» F D
              have h46 : LT F D F G := ⟨D, h44, h45⟩
              have h47 : EE F G F G := «cn:congruencereflexive» F G
              have h48 : LT F G F A := ⟨G, h41, h47⟩
              have h49 : LT F D F A := «lemma:lessthantransitive» F D F G F A h46 h48
              have h50 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h49 h15
              have h51 : IC D J := ⟨F, P, Q, h1, Or.inr (h50)⟩
              exact h51
            · have h54 : D = F := «lemma:equalitysymmetric» F D h53
              have h55 : IC D J := ⟨F, P, Q, h1, Or.inl h54⟩
              exact h55
            · have h58 : BE D F G := «axiom:betweennesssymmetry» G F D h57
              have h59 : EE D F D F := «cn:congruencereflexive» D F
              have h60 : LT D F D G := ⟨F, h58, h59⟩
              have h61 : EE D F F D := «cn:equalityreverse» D F
              have h62 : LT F D D G := «lemma:lessthancongruence2» D F D G F D h60 h61
              have h63 : EE D G G A := («lemma:congruenceflip» G D G A h21).2.1
              have h64 : LT F D G A := «lemma:lessthancongruence» F D D G G A h62 h63
              have h65 : BE A G F := «axiom:betweennesssymmetry» F G A h41
              have h66 : EE A G A G := «cn:congruencereflexive» A G
              have h67 : LT A G A F := ⟨G, h65, h66⟩
              have h68 : EE A G G A := «cn:equalityreverse» A G
              have h69 : LT G A A F := «lemma:lessthancongruence2» A G A F G A h67 h68
              have h70 : EE A F F A := «cn:equalityreverse» A F
              have h71 : LT G A F A := «lemma:lessthancongruence» G A A F F A h69 h70
              have h72 : LT F D F A := «lemma:lessthantransitive» F D G A F A h64 h71
              have h73 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h72 h15
              have h74 : IC D J := ⟨F, P, Q, h1, Or.inr (h73)⟩
              exact h74
          have h77 : TI K J A := ⟨D, h10, h23, h76⟩
          have h78 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := Or.inr (Or.inl h77)
          exact h78
        · have h173 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
            have hor : (BE A F G) ∨ (¬(BE A F G)) := Classical.byCases (fun h : BE A F G => Or.inl h) (fun h => Or.inr h)
            rcases hor with h82 | h122
            · have h83 : BE G F A := «axiom:betweennesssymmetry» A F G h82
              have h118 : IC U K := by
                rcases h30 with h85 | h95 | h99
                · have h86 : BE G U F := «axiom:betweennesssymmetry» F U G h85
                  have h87 : EE G U G U := «cn:congruencereflexive» G U
                  have h88 : LT G U G F := ⟨U, h86, h87⟩
                  have h89 : EE G F G F := «cn:congruencereflexive» G F
                  have h90 : LT G F G A := ⟨F, h83, h89⟩
                  have h91 : LT G U G A := «lemma:lessthantransitive» G U G F G A h88 h90
                  have h92 : LT G U R S := «lemma:lessthancongruence» G U G A R S h91 h16
                  have h93 : IC U K := ⟨G, R, S, h2, Or.inr (h92)⟩
                  exact h93
                · have h96 : U = G := «lemma:equalitysymmetric» G U h95
                  have h97 : IC U K := ⟨G, R, S, h2, Or.inl h96⟩
                  exact h97
                · have h100 : BE U G F := «axiom:betweennesssymmetry» F G U h99
                  have h101 : EE U G U G := «cn:congruencereflexive» U G
                  have h102 : LT U G U F := ⟨G, h100, h101⟩
                  have h103 : EE U G G U := «cn:equalityreverse» U G
                  have h104 : LT G U U F := «lemma:lessthancongruence2» U G U F G U h102 h103
                  have h105 : EE U F F A := («lemma:congruenceflip» F U F A h27).2.1
                  have h106 : LT G U F A := «lemma:lessthancongruence» G U U F F A h104 h105
                  have h107 : BE A F G := «axiom:betweennesssymmetry» G F A h83
                  have h108 : EE A F A F := «cn:congruencereflexive» A F
                  have h109 : LT A F A G := ⟨F, h107, h108⟩
                  have h110 : EE A F F A := «cn:equalityreverse» A F
                  have h111 : LT F A A G := «lemma:lessthancongruence2» A F A G F A h109 h110
                  have h112 : EE A G G A := «cn:equalityreverse» A G
                  have h113 : LT F A G A := «lemma:lessthancongruence» F A A G G A h111 h112
                  have h114 : LT G U G A := «lemma:lessthantransitive» G U F A G A h106 h113
                  have h115 : LT G U R S := «lemma:lessthancongruence» G U G A R S h114 h16
                  have h116 : IC U K := ⟨G, R, S, h2, Or.inr (h115)⟩
                  exact h116
              have h119 : TI J K A := ⟨U, h4, h29, h118⟩
              have h120 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := Or.inl h119
              exact h120
            · have h170 : TI J K A := by
                have hf : (¬(TI J K A)) → False := by
                  intro h123
                  have h124 : NC F A G := ⟨h12, h3, h14, h39, h80, h122⟩
                  have h125 : NC A G F := («lemma:NCorder» F A G h124).2.1
                  have h126 : TR A G F := h125
                  have h127 : TG G A A F G F := «proposition:20» A G F h126
                  have h128 : NC F G A := («lemma:NCorder» F A G h124).2.2.2.1
                  have h129 : TR F G A := h128
                  have h130 : TG G F F A G A := «proposition:20» F G A h129
                  have h131 : EE R S G D := «lemma:congruencesymmetric» G D R S h22
                  have h132 : EE G A G D := «lemma:congruencetransitive» G A R S G D h16 h131
                  have h151 : IC D J := by
                    rcases h24 with h134 | h142 | h146
                    · have h135 : LT D F A F := «lemma:togethersplit» G A F D h127 h132 h134 h13
                      have h136 : EE D F F D := «cn:equalityreverse» D F
                      have h137 : LT F D A F := «lemma:lessthancongruence2» D F A F F D h135 h136
                      have h138 : EE A F P Q := («lemma:congruenceflip» F A P Q h15).2.1
                      have h139 : LT F D P Q := «lemma:lessthancongruence» F D A F P Q h137 h138
                      have h140 : IC D J := ⟨F, P, Q, h1, Or.inr (h139)⟩
                      exact h140
                    · have h143 : D = F := «lemma:equalitysymmetric» F D h142
                      have h144 : IC D J := ⟨F, P, Q, h1, Or.inl h143⟩
                      exact h144
                    · have h147 : LT F D F A := «lemma:togethersubtract» G F A D h130 h132 h146
                      have h148 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h147 h15
                      have h149 : IC D J := ⟨F, P, Q, h1, Or.inr (h148)⟩
                      exact h149
                  obtain ⟨E, h152⟩ := «lemma:localextension» F G A h3 h13
                  have h153 : BE F G E := h152.1
                  have h154 : EE G E G A := h152.2
                  have h155 : EE G E R S := «lemma:congruencetransitive» G E G A R S h154 h16
                  have h156 : ON E K := ⟨R, S, G, h2, h155, h18⟩
                  have h157 : NC G F A := («lemma:NCorder» F G A h128).1
                  have h158 : TR G F A := h157
                  have h159 : TG F G G A F A := «proposition:20» G F A h158
                  have h160 : EE F G F G := «cn:congruencereflexive» F G
                  have h161 : EE F A F A := «cn:congruencereflexive» F A
                  have h162 : LT F A F E := («lemma:together» F G G A F A F G E F A h159 h160 h154 h153 h161).1
                  obtain ⟨H, h163⟩ := id h162
                  have h164 : BE F H E := h163.1
                  have h165 : EE F H F A := h163.2
                  have h166 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q h165 h15
                  have h167 : OC E J := ⟨H, F, P, Q, h1, h164, h166⟩
                  have h168 : CC K J := ⟨D, E, h23, h156, h151, h167⟩
                  have h169 : ¬(CC K J) := h5.2.2.2
                  exact h169 h168
                exact Classical.byContradiction hf
              have h171 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := Or.inl h170
              exact h171
          exact h173
      exact h175
  exact h177

end Euclid
