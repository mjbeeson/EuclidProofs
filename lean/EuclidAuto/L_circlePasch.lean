import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_6c
import EuclidAuto.L_III_02converse
import EuclidAuto.L_collinear4
import EuclidAuto.L_nothreeoncircle
import EuclidAuto.PropIII_02
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:circlePasch» (F A B C P Q E : 𝕄) (h1 : EE F A F B) (h2 : EE F A F C) (h3 : EE F A F P) (h4 : EE F A F Q) (h5 : NE A B) (h6 : NE A C) (h7 : NE B C) (h8 : NE P Q) (h9 : BE B E C) (h10 : BE P E Q) (h11 : NE A P) (h12 : NE A Q) (h13 : NE P B) (h14 : NE P C) (h15 : NE Q B) (h16 : NE Q C) :
    (CR P Q A B) ∨ (CR P Q A C) := by
  have h24 : NE F A := by
    intro h17
    have h21 : EE A A A B := by subst h17; exact h1
    have h23 : NE A A := «axiom:nocollapse» A B A A h5 (by bk)
    exact h23 (show A = A by bk)
  obtain ⟨J, h25⟩ := «postulate:Euclid3» F A h24
  have h27 : ON A J := ⟨F, A, F, h25, (show EE F A F A by bk), h24⟩
  have h29 : ON B J := ⟨F, A, F, h25, (show EE F B F A by bk), h24⟩
  have h31 : ON C J := ⟨F, A, F, h25, (show EE F C F A by bk), h24⟩
  have h33 : ON P J := ⟨F, A, F, h25, (show EE F P F A by bk), h24⟩
  have h35 : ON Q J := ⟨F, A, F, h25, (show EE F Q F A by bk), h24⟩
  have h43 : CO P E Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h52 : (CR A C Q P) ∨ (CR A Q C P) ∨ (CR A P Q C) := by
    have hf : (¬((CR A C Q P) ∨ (CR A Q C P) ∨ (CR A P Q C))) → False := by
      intro h46
      have h47 : (¬(CR A C Q P)) ∧ (¬(CR A Q C P)) ∧ (¬(CR A P Q C)) := ⟨fun h => h46 (Or.inl h), fun h => h46 (Or.inr (Or.inl h)), fun h => h46 (Or.inr (Or.inr (h)))⟩
      have h51 : CR A C Q P := «postulate:cyclicquad» F A Q C P h4 h2 h3 h12 h6 h11 h16 (by bk) (by bk) h24 (by bk) (by bk)
      exact (show ¬(CR A C Q P) by bk) h51
    exact Classical.byContradiction hf
  have h125 : (CR P Q A B) ∨ (CR P Q A C) := by
    rcases h52 with h54 | h62 | h94
    · obtain ⟨M, h55⟩ := id h54
      have h59 : CR P Q A C := ⟨M, (show BE P M Q by bk), (show BE A M C by bk)⟩
      exact (show (CR P Q A B) ∨ (CR P Q A C) by bk)
    · obtain ⟨M, h63⟩ := id h62
      have h71 : NC Q P C := by
        have hf : (CO Q P C) → False := by
          intro h68
          have h70 : Q = C := «lemma:nothreeoncircle» J F F A P Q C h25 h24 h33 h35 h31 (by bk) h8 h14
          exact h16 h70
        exact nc_of_not_co hf
      obtain ⟨D, h72⟩ := «postulate:Pasch-inner» Q E P C M (by bk) (by bk) h71
      have h76 : BE B E D := «lemma:3.6c» B E C D h9 (by bk)
      have h77 : BE Q D A := «lemma:3.6b» Q D M A (by bk) (by bk)
      have h80 : NC Q A B := by
        have hf : (CO Q A B) → False := by
          intro h78
          have h79 : B = Q := «lemma:nothreeoncircle» J F F A A B Q h25 h24 h27 h29 h35 h78 h5 h12
          exact (show NE B Q by bk) h79
        exact nc_of_not_co hf
      obtain ⟨G, h81⟩ := «postulate:Pasch-outer» B E D Q A h76 h77 h80
      have h84 : IC G J := «proposition:III.02» J F F A B A G h25 h29 h27 (by bk)
      have h85 : CO Q E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q E G by bk)))))
      have h87 : CO Q P G := «lemma:collinear4» E Q P G (by bk) (by bk) (by bk)
      have h89 : BE P G Q := «lemma:III.02converse» J F F A P Q G h25 h24 h33 h35 h8 (by bk) h84
      have h91 : CR P Q A B := ⟨G, h89, (show BE A G B by bk)⟩
      exact (show (CR P Q A B) ∨ (CR P Q A C) by bk)
    · obtain ⟨M, h95⟩ := id h94
      have h103 : NC P Q C := by
        have hf : (CO P Q C) → False := by
          intro h100
          have h102 : P = C := «lemma:nothreeoncircle» J F F A Q P C h25 h24 h35 h33 h31 (by bk) (by bk) h16
          exact h14 h102
        exact nc_of_not_co hf
      obtain ⟨D, h104⟩ := «postulate:Pasch-inner» P E Q C M h10 (by bk) h103
      have h108 : BE B E D := «lemma:3.6c» B E C D h9 (by bk)
      have h109 : BE P D A := «lemma:3.6b» P D M A (by bk) (by bk)
      have h112 : NC P A B := by
        have hf : (CO P A B) → False := by
          intro h110
          have h111 : B = P := «lemma:nothreeoncircle» J F F A A B P h25 h24 h27 h29 h33 h110 h5 h11
          exact (show NE B P by bk) h111
        exact nc_of_not_co hf
      obtain ⟨G, h113⟩ := «postulate:Pasch-outer» B E D P A h108 h109 h112
      have h116 : IC G J := «proposition:III.02» J F F A B A G h25 h29 h27 (by bk)
      have h117 : CO P E G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P E G by bk)))))
      have h119 : CO P Q G := «lemma:collinear4» E P Q G (by bk) (by bk) (by bk)
      have h120 : BE P G Q := «lemma:III.02converse» J F F A P Q G h25 h24 h33 h35 h8 h119 h116
      have h122 : CR P Q A B := ⟨G, h120, (show BE A G B by bk)⟩
      exact (show (CR P Q A B) ∨ (CR P Q A C) by bk)
  exact h125

end Euclid
