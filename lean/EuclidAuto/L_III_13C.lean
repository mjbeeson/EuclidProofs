import EuclidAuto.Basic
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_localextension
import EuclidAuto.L_ray1
import EuclidAuto.L_together
import EuclidAuto.L_togethersplit
import EuclidAuto.L_togethersubtract
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.13C» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : NE F G) (h4 : CT J K A) :
    (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
  have h5 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h4
  have h10 : CT K J A := ⟨(show ON A K by bk), (show ON A J by bk), (show ¬(CC K J) by bk), (show ¬(CC J K) by bk)⟩
  have h12 : NE F A := «lemma:centernotoncircle» J F P Q A h1 (by bk)
  have h13 : NE G A := «lemma:centernotoncircle» K G R S A h2 (by bk)
  have h15 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 (by bk)
  have h16 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 (by bk)
  have h17 : NE P Q := «axiom:nocollapse» F A P Q h12 h15
  have h18 : NE R S := «axiom:nocollapse» G A R S h13 h16
  obtain ⟨D, h19⟩ := «lemma:layoff» G F G A (by bk) h13
  have h22 : EE G D R S := «lemma:congruencetransitive» G D G A R S (by bk) h16
  have h23 : ON D K := ⟨R, S, G, h2, h22, h18⟩
  have h24 : (BE G D F) ∨ (F = D) ∨ (BE G F D) := «lemma:ray1» G F D (by bk)
  obtain ⟨U, h25⟩ := «lemma:layoff» F G F A h3 h12
  have h28 : EE F U P Q := «lemma:congruencetransitive» F U F A P Q (by bk) h15
  have h29 : ON U J := ⟨P, Q, F, h1, h28, h17⟩
  have h30 : (BE F U G) ∨ (G = U) ∨ (BE F G U) := «lemma:ray1» F G U (by bk)
  have h177 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
    have hor : (BE F A G) ∨ (¬(BE F A G)) := Classical.byCases (fun h : BE F A G => Or.inl h) (fun h => Or.inr h)
    rcases hor with h32 | h39
    · have h33 : OC G J := ⟨A, F, P, Q, h1, h32, h15⟩
      have h35 : OC F K := ⟨A, G, R, S, h2, (show BE G A F by bk), h16⟩
      have h36 : TX J K A := ⟨F, P, Q, G, R, S, h4, h1, h2, h35, h33⟩
      exact (show (TI J K A) ∨ (TI K J A) ∨ (TX J K A) by bk)
    · have h175 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
        have hor : (BE F G A) ∨ (¬(BE F G A)) := Classical.byCases (fun h : BE F G A => Or.inl h) (fun h => Or.inr h)
        rcases hor with h41 | h80
        · have h76 : IC D J := by
            rcases h24 with h43 | h53 | h57
            · have h46 : LT F D F G := ⟨D, (show BE F D G by bk), (show EE F D F D by bk)⟩
              have h48 : LT F G F A := ⟨G, h41, (show EE F G F G by bk)⟩
              have h49 : LT F D F A := «lemma:lessthantransitive» F D F G F A h46 h48
              have h50 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h49 h15
              have h51 : IC D J := ⟨F, P, Q, h1, Or.inr (h50)⟩
              exact h51
            · have h55 : IC D J := ⟨F, P, Q, h1, Or.inl (show D = F by bk)⟩
              exact h55
            · have h60 : LT D F D G := ⟨F, (show BE D F G by bk), (show EE D F D F by bk)⟩
              have h61 : EE D F F D := «cn:equalityreverse» D F
              have h62 : LT F D D G := «lemma:lessthancongruence2» D F D G F D h60 h61
              have h64 : LT F D G A := «lemma:lessthancongruence» F D D G G A h62 (by bk)
              have h67 : LT A G A F := ⟨G, (show BE A G F by bk), (show EE A G A G by bk)⟩
              have h68 : EE A G G A := «cn:equalityreverse» A G
              have h69 : LT G A A F := «lemma:lessthancongruence2» A G A F G A h67 h68
              have h70 : EE A F F A := «cn:equalityreverse» A F
              have h71 : LT G A F A := «lemma:lessthancongruence» G A A F F A h69 h70
              have h72 : LT F D F A := «lemma:lessthantransitive» F D G A F A h64 h71
              have h73 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h72 h15
              have h74 : IC D J := ⟨F, P, Q, h1, Or.inr (h73)⟩
              exact h74
          have h77 : TI K J A := ⟨D, h10, h23, h76⟩
          exact (show (TI J K A) ∨ (TI K J A) ∨ (TX J K A) by bk)
        · have h173 : (TI J K A) ∨ (TI K J A) ∨ (TX J K A) := by
            have hor : (BE A F G) ∨ (¬(BE A F G)) := Classical.byCases (fun h : BE A F G => Or.inl h) (fun h => Or.inr h)
            rcases hor with h82 | h122
            · have h118 : IC U K := by
                rcases h30 with h85 | h95 | h99
                · have h88 : LT G U G F := ⟨U, (show BE G U F by bk), (show EE G U G U by bk)⟩
                  have h90 : LT G F G A := ⟨F, (show BE G F A by bk), (show EE G F G F by bk)⟩
                  have h91 : LT G U G A := «lemma:lessthantransitive» G U G F G A h88 h90
                  have h92 : LT G U R S := «lemma:lessthancongruence» G U G A R S h91 h16
                  have h93 : IC U K := ⟨G, R, S, h2, Or.inr (h92)⟩
                  exact h93
                · have h97 : IC U K := ⟨G, R, S, h2, Or.inl (show U = G by bk)⟩
                  exact h97
                · have h102 : LT U G U F := ⟨G, (show BE U G F by bk), (show EE U G U G by bk)⟩
                  have h103 : EE U G G U := «cn:equalityreverse» U G
                  have h104 : LT G U U F := «lemma:lessthancongruence2» U G U F G U h102 h103
                  have h106 : LT G U F A := «lemma:lessthancongruence» G U U F F A h104 (by bk)
                  have h109 : LT A F A G := ⟨F, (show BE A F G by bk), (show EE A F A F by bk)⟩
                  have h110 : EE A F F A := «cn:equalityreverse» A F
                  have h111 : LT F A A G := «lemma:lessthancongruence2» A F A G F A h109 h110
                  have h112 : EE A G G A := «cn:equalityreverse» A G
                  have h113 : LT F A G A := «lemma:lessthancongruence» F A A G G A h111 h112
                  have h114 : LT G U G A := «lemma:lessthantransitive» G U F A G A h106 h113
                  have h115 : LT G U R S := «lemma:lessthancongruence» G U G A R S h114 h16
                  have h116 : IC U K := ⟨G, R, S, h2, Or.inr (h115)⟩
                  exact h116
              have h119 : TI J K A := ⟨U, h4, h29, h118⟩
              exact (show (TI J K A) ∨ (TI K J A) ∨ (TX J K A) by bk)
            · have h170 : TI J K A := by
                have hf : (¬(TI J K A)) → False := by
                  intro h123
                  have h124 : NC F A G := ⟨h12, h3, (show NE A G by bk), h39, h80, h122⟩
                  have h126 : TR A G F := (show NC A G F by bk)
                  have h127 : TG G A A F G F := «proposition:20» A G F h126
                  have h129 : TR F G A := (show NC F G A by bk)
                  have h130 : TG G F F A G A := «proposition:20» F G A h129
                  have h132 : EE G A G D := «lemma:congruencetransitive» G A R S G D h16 (by bk)
                  have h151 : IC D J := by
                    rcases h24 with h134 | h142 | h146
                    · have h135 : LT D F A F := «lemma:togethersplit» G A F D h127 h132 h134 h13
                      have h136 : EE D F F D := «cn:equalityreverse» D F
                      have h137 : LT F D A F := «lemma:lessthancongruence2» D F A F F D h135 h136
                      have h139 : LT F D P Q := «lemma:lessthancongruence» F D A F P Q h137 (by bk)
                      have h140 : IC D J := ⟨F, P, Q, h1, Or.inr (h139)⟩
                      exact h140
                    · have h144 : IC D J := ⟨F, P, Q, h1, Or.inl (show D = F by bk)⟩
                      exact h144
                    · have h147 : LT F D F A := «lemma:togethersubtract» G F A D h130 h132 h146
                      have h148 : LT F D P Q := «lemma:lessthancongruence» F D F A P Q h147 h15
                      have h149 : IC D J := ⟨F, P, Q, h1, Or.inr (h148)⟩
                      exact h149
                  obtain ⟨E, h152⟩ := «lemma:localextension» F G A h3 h13
                  have h155 : EE G E R S := «lemma:congruencetransitive» G E G A R S (by bk) h16
                  have h156 : ON E K := ⟨R, S, G, h2, h155, h18⟩
                  have h158 : TR G F A := (show NC G F A by bk)
                  have h159 : TG F G G A F A := «proposition:20» G F A h158
                  have h162 : LT F A F E := («lemma:together» F G G A F A F G E F A h159 (by bk) (by bk) (by bk) (by bk)).1
                  obtain ⟨H, h163⟩ := id h162
                  have h166 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q (by bk) h15
                  have h167 : OC E J := ⟨H, F, P, Q, h1, (show BE F H E by bk), h166⟩
                  have h168 : CC K J := ⟨D, E, h23, h156, h151, h167⟩
                  exact (show ¬(CC K J) by bk) h168
                exact Classical.byContradiction hf
              exact (show (TI J K A) ∨ (TI K J A) ∨ (TX J K A) by bk)
          exact h173
      exact h175
  exact h177

end Euclid
