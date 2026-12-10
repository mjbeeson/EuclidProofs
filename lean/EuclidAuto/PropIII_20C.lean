import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_insideisosceles
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_localextension
import EuclidAuto.L_outsideisosceles
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_trichotomy2
import EuclidAuto.PropIII_20B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20C» (E D C B K M U V : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : EE E K E M) (h7 : BE K E M) (h8 : BE D U B) (h9 : BE D V C) (h10 : CO K M U) (h11 : CO K M V) (h12 : BE V U E) :
    DA B E C B D C := by
  have h14 : EE E C E B := «lemma:congruencetransitive» E C E D E B (by bk) h2
  have h16 : EE E B E D := «lemma:congruencetransitive» E B E C E D (by bk) (by bk)
  obtain ⟨G, h19⟩ := «lemma:localextension» D E D (by bk) (by bk)
  have h22 : CO D B U := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h23 : CO D C V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h9)))))
  have h25 : CO D B D := Or.inr (Or.inl (show D = D by bk))
  have h29 : NC U D C := «lemma:NChelper» D B C U D h3 h22 h25 (by bk)
  have h34 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h37 : NC D V U := «lemma:NChelper» C D U D V (by bk) h34 (by bk) (by bk)
  have h40 : CO K E M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h44 : CO M E U := «lemma:collinear4» K M E U (by bk) (by bk) (by bk)
  have h46 : CO M E V := «lemma:collinear4» K M E V (by bk) (by bk) (by bk)
  have h49 : CO E U V := «lemma:collinear4» M E U V h44 h46 (by bk)
  have h54 : RA D V C := «lemma:ray4» D C V (Or.inr (Or.inr (h9))) (by bk)
  have h59 : TR D C E := (show NC D C E by bk)
  obtain ⟨P, h60⟩ := «postulate:Pasch-outer» E U V D C (by bk) h9 (by bk)
  have h63 : RA D U P := «lemma:ray4» D P U (Or.inr (Or.inr ((show BE D U P by bk)))) (by bk)
  have h66 : RA D U B := «lemma:ray4» D B U (Or.inr (Or.inr (h8))) (by bk)
  have h67 : RA D B P := «lemma:ray3» D U B P h66 h63
  have h69 : CO E D G := Or.inr (Or.inr (Or.inr (Or.inl (show BE D E G by bk))))
  have h71 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h74 : NC G D C := «lemma:NChelper» E D C G D (by bk) h69 h71 (by bk)
  have h79 : LT E P E C := ⟨P, (show BE E P C by bk), (show EE E P E P by bk)⟩
  have h80 : LT E P E B := «lemma:lessthancongruence» E P E C E B h79 h14
  have h81 : (BE D P B) ∨ (B = P) ∨ (BE D B P) := «lemma:ray1» D B P (by bk)
  have h105 : BE B P D := by
    rcases h81 with h83 | h86 | h92
    · exact (show BE B P D by bk)
    · have h90 : BE B P D := by
        have hf : (¬(BE B P D)) → False := by
          intro h87
          have h88 : LT E P E P := by subst h86; exact h80
          have h89 : ¬(LT E P E P) := «lemma:trichotomy2» E P E P h88
          exact h89 h88
        exact Classical.byContradiction hf
      exact h90
    · have h95 : TR E B D := (show NC E B D by bk)
      have h97 : LT E D E P := «lemma:outsideisosceles» E B D P h95 (by bk) (by bk)
      have h103 : BE B P D := by
        have hf : (¬(BE B P D)) → False := by
          intro h98
          have h100 : LT E C E P := «lemma:lessthancongruence2» E D E P E C h97 (by bk)
          have h101 : ¬(LT E P E C) := «lemma:trichotomy2» E C E P h100
          have h102 : LT E P E C := ⟨P, (show BE E P C by bk), (show EE E P E P by bk)⟩
          exact h101 h102
        exact Classical.byContradiction hf
      exact h103
  obtain ⟨R, h109⟩ := «postulate:Pasch-outer» C P E D G (by bk) (by bk) (by bk)
  have h118 : CO D G G := Or.inr (Or.inr (Or.inl (show G = G by bk)))
  have h119 : CO D E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D E G by bk)))))
  have h122 : NC E G C := «lemma:NChelper» D G C E G (by bk) (by bk) h118 (by bk)
  have h123 : TR E G C := h122
  have h124 : EE E G E C := «lemma:congruencetransitive» E G E D E C (by bk) h1
  have h125 : LT E R E C := «lemma:insideisosceles» E G C R h123 h124 (by bk)
  have h126 : LT E R E B := «lemma:lessthancongruence» E R E C E B h125 h14
  have h134 : ¬(BE R B D) := by
    intro h127
    have h129 : TR E B D := (show NC E B D by bk)
    have h130 : LT E D E R := «lemma:outsideisosceles» E B D R h129 h16 h127
    have h132 : LT E B E R := «lemma:lessthancongruence2» E D E R E B h130 (by bk)
    have h133 : ¬(LT E R E B) := «lemma:trichotomy2» E B E R h132
    exact h133 h126
  have h139 : RA P B R := ⟨D, (show BE D P R by bk), (show BE D P B by bk)⟩
  have h140 : (BE P R B) ∨ (B = R) ∨ (BE P B R) := «lemma:ray1» P B R h139
  have h236 : DA B E C B D C := by
    rcases h140 with h142 | h210 | h216
    · have h147 : CO D P B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D P B by bk)))))
      have h150 : CO D B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
      have h152 : NC P B E := «lemma:NChelper» D B E P B (by bk) (by bk) h150 (by bk)
      have h155 : CO E P E := Or.inr (Or.inl (show E = E by bk))
      have h156 : CO E P C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E P C by bk)))))
      have h158 : NC E C B := «lemma:NChelper» E P B E C (by bk) h155 h156 (by bk)
      obtain ⟨Q, h160⟩ := «postulate:Pasch-outer» B R P C E (by bk) (by bk) (by bk)
      have h165 : LT E Q E B := ⟨Q, (show BE E Q B by bk), (show EE E Q E Q by bk)⟩
      have h166 : RA R Q G := ⟨C, (show BE C R G by bk), (show BE C R Q by bk)⟩
      have h168 : RA C R Q := «lemma:ray4» C Q R (Or.inr (Or.inr ((show BE C R Q by bk)))) (by bk)
      have h170 : RA C R G := «lemma:ray4» C G R (Or.inr (Or.inr ((show BE C R G by bk)))) (by bk)
      have h171 : RA C G Q := «lemma:ray3» C R G Q h170 h168
      have h172 : (BE C Q G) ∨ (G = Q) ∨ (BE C G Q) := «lemma:ray1» C G Q h171
      have h198 : BE C Q G := by
        rcases h172 with h174 | h176 | h185
        · exact h174
        · have h177 : LT E G E B := by subst h176; exact h165
          have h178 : EE E G E B := «lemma:congruencetransitive» E G E C E B h124 h14
          have h180 : LT E G E G := «lemma:lessthancongruence» E G E B E G h177 (by bk)
          have h183 : BE C Q G := by
            have hf : (¬(BE C Q G)) → False := by
              intro h181
              have h182 : ¬(LT E G E G) := «lemma:trichotomy2» E G E G h180
              exact h182 h180
            exact Classical.byContradiction hf
          exact h183
        · have h187 : TR E G C := (show NC E G C by bk)
          have h190 : LT E C E Q := «lemma:outsideisosceles» E G C Q h187 (by bk) (by bk)
          have h192 : LT E B E Q := «lemma:lessthancongruence2» E C E Q E B h190 (by bk)
          have h193 : LT E B E B := «lemma:lessthantransitive» E B E Q E B h192 h165
          have h196 : BE C Q G := by
            have hf : (¬(BE C Q G)) → False := by
              intro h194
              have h195 : ¬(LT E B E B) := «lemma:trichotomy2» E B E B h193
              exact h195 h193
            exact Classical.byContradiction hf
          exact h196
      have h208 : DA B E C B D C := «proposition:III.20B» E D C B P Q G (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
      exact h208
    · have h214 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h211
          have h212 : LT E B E B := by subst h210; exact h126
          have h213 : ¬(LT E B E B) := «lemma:trichotomy2» E B E B h212
          exact h213 h212
        exact Classical.byContradiction hf
      exact h214
    · have h219 : BE R B D := «lemma:3.6b» R B P D (by bk) (by bk)
      have h222 : TR E B D := (show NC E B D by bk)
      have h223 : LT E D E R := «lemma:outsideisosceles» E B D R h222 (by bk) h219
      have h225 : LT E B E R := «lemma:lessthancongruence2» E D E R E B h223 (by bk)
      have h229 : TR E G C := (show NC E G C by bk)
      have h230 : LT E R E C := «lemma:insideisosceles» E G C R h229 (by bk) (by bk)
      have h231 : LT E R E B := «lemma:lessthancongruence» E R E C E B h230 h14
      have h234 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h232
          have h233 : ¬(LT E B E R) := «lemma:trichotomy2» E R E B h231
          exact h233 h225
        exact Classical.byContradiction hf
      exact h234
  exact h236

end Euclid
