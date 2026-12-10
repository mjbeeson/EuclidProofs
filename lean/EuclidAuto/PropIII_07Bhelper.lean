import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_III_02converse
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_oncircle
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper» (J E D A F G H : 𝕄) (h1 : CI J E E D) (h2 : BE A E D) (h3 : BE A E F) (h4 : ON G J) (h5 : ON H J) (h6 : ON A J) (h7 : NE G H) (h8 : EE F G F H) (h9 : NC A H D) :
    ¬(CR A G H D) := by
  have h11 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h4
  have h13 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h3))) (by bk)
  have h15 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h20 : ¬(EE A F A E) := by
    intro h17
    have h18 : F = E := «lemma:layoffunique» A E F E h13 h15 h17
    exact (show NE E F by bk) (show E = F by bk)
  have h208 : ¬(CR A G H D) := by
    intro h21
    obtain ⟨P, h22⟩ := id h21
    obtain ⟨Q, h27⟩ := «postulate:Pasch-inner» H P D A E (by bk) (by bk) (by bk)
    have h30 : BE Q P G := «lemma:3.6a» A Q P G (by bk) (by bk)
    have h80 : NC H E G := by
      have hf : (CO H E G) → False := by
        intro h32
        have h33 : CO H Q E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H Q E by bk)))))
        have h36 : CO E Q G := «lemma:collinear4» H E Q G (by bk) h32 (by bk)
        have h38 : CO Q P G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))
        have h39 : CO A Q P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A Q P by bk)))))
        have h43 : CO Q A G := «lemma:collinear4» P Q A G (by bk) (by bk) (by bk)
        have h46 : CO G A E := «lemma:collinear4» Q G A E (by bk) (by bk) (by bk)
        have h48 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E D by bk)))))
        have h53 : CO A G D := «lemma:collinear4» E A G D (by bk) (by bk) (by bk)
        have h55 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h6
        have h58 : EE E A E G := «lemma:congruencetransitive» E A E D E G h55 (by bk)
        have h64 : D = G := by
          have hf : (NE D G) → False := by
            intro h61
            have h62 : NC A D G := «lemma:circleNC» E A D G h55 h58 (by bk) (by bk) (by bk) h61
            exact nc_co_false (show NC A G D by bk) h53
          exact Classical.byContradiction hf
        have h67 : CO A Q D := by have hr := (show CO A Q G by bk); subst h64; exact hr
        have h71 : CO D E Q := «lemma:collinear4» A D E Q (by bk) (by bk) (by bk)
        have h75 : CO E D H := «lemma:collinear4» Q E D H (by bk) (by bk) (by bk)
        have h78 : CO D H A := «lemma:collinear4» E D H A h75 (by bk) (by bk)
        exact nc_co_false h9 (show CO A H D by bk)
      exact nc_of_not_co hf
    obtain ⟨M, h81⟩ := «postulate:Pasch-outer» G P Q H E (by bk) (by bk) h80
    have h85 : ON D J := ⟨E, D, E, h1, (show EE E D E D by bk), (show NE E D by bk)⟩
    have h87 : CO H P M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H P M by bk)))))
    have h88 : CO H P D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H P D by bk)))))
    have h93 : CO H M D := «lemma:collinear4» P H M D (by bk) (by bk) (by bk)
    have h97 : LT E M E G := ⟨M, (show BE E M G by bk), (show EE E M E M by bk)⟩
    have h98 : LT E M E D := «lemma:lessthancongruence» E M E G E D h97 h11
    have h99 : IC M J := ⟨E, E, D, h1, Or.inr (h98)⟩
    have h100 : BE H M D := «lemma:III.02converse» J E E D H D M h1 (by bk) h5 h85 (by bk) (by bk) h99
    have h108 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
    have h109 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
    have h115 : CO A P G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A P G by bk)))))
    have h122 : NE G D := by
      intro h117
      have h118 : CO P D A := by have hr := (show CO P G A by bk); subst h117; exact hr
      have h120 : CO D H A := «lemma:collinear4» P D H A (by bk) h118 (by bk)
      exact nc_co_false h9 (show CO A H D by bk)
    have h127 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h6
    have h128 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h4
    have h130 : EE E A E G := «lemma:congruencetransitive» E A E D E G h127 (by bk)
    have h131 : NC A D G := «lemma:circleNC» E A D G h127 h130 (by bk) (by bk) (by bk) (by bk)
    have h139 : NC D E G := by
      have hf : (CO D E G) → False := by
        intro h132
        have h134 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E D by bk)))))
        have h137 : CO D G A := «lemma:collinear4» E D G A (by bk) (by bk) (by bk)
        exact nc_co_false h131 (show CO A D G by bk)
      exact nc_of_not_co hf
    have h142 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
    have h143 : RA E G M := «lemma:ray4» E M G (Or.inl (show BE E M G by bk)) (by bk)
    have h144 : EA D E G D E M := «lemma:equalangleshelper» D E G D E G D M (by bk) h142 h143
    have h145 : RA E G M := «lemma:ray4» E M G (Or.inl (show BE E M G by bk)) (by bk)
    have h147 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
    have h149 : AO D E G D E H := ⟨D, M, H, (show BE D M H by bk), h142, h147, h144⟩
    have h153 : EE E H E D := «lemma:oncircle» J E E D H h1 (by bk) h5
    have h154 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h4
    have h156 : EE E H E G := «lemma:congruencetransitive» E H E D E G h153 (by bk)
    have h159 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h3))) (by bk)
    have h160 : RA A E D := «lemma:ray4» A D E (Or.inr (Or.inr ((show BE A E D by bk)))) (by bk)
    have h162 : RA E G G := «lemma:ray4» E G G (Or.inr (Or.inl (show G = G by bk))) (by bk)
    have h171 : NC D E H := by
      have hf : (CO D E H) → False := by
        intro h164
        have h165 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E D by bk)))))
        have h169 : CO D A H := «lemma:collinear4» E D A H (by bk) (by bk) (by bk)
        exact nc_co_false h9 (show CO A H D by bk)
      exact nc_of_not_co hf
    have h176 : RA E D F := ⟨A, (show BE A E F by bk), (show BE A E D by bk)⟩
    have h179 : EA D E H F E H := «lemma:equalangleshelper» D E H D E H F H (by bk) h176 (by bk)
    have h180 : EA D E G F E G := «lemma:equalangleshelper» D E G D E G F G (by bk) h176 (by bk)
    have h184 : AO F E G D E H := «lemma:angleorderrespectscongruence2» D E G D E H F E G (by bk) (by bk)
    have h185 : AO F E G F E H := «lemma:angleorderrespectscongruence» F E G D E H F E H h184 (by bk)
    have h193 : NC F E G := by
      have hf : (CO F E G) → False := by
        intro h186
        have h187 : CO E D F := «lemma:rayimpliescollinear» E D F h176
        have h190 : CO E G D := «lemma:collinear4» F E G D h186 (by bk) (by bk)
        exact nc_co_false (show NC D E G by bk) (show CO D E G by bk)
      exact nc_of_not_co hf
    have h197 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
    have h199 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h4
    have h205 : EA F E G F E H := ⟨F, G, F, H, h197, (show RA E G G by bk), h197, (show RA E H H by bk), (show EE E F E F by bk), (show EE E G E H by bk), (show EE F G F H by bk), h193⟩
    have h206 : AO F E G F E G := «lemma:angleorderrespectscongruence» F E G F E H F E G h185 h205
    have h207 : ¬(AO F E G F E G) := «lemma:angletrichotomy» F E G F E G h206
    exact h207 h206
  exact h208

end Euclid
