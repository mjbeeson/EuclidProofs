import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossflip
import EuclidAuto.L_crosssymmetric
import EuclidAuto.L_droppedperpendicularunique
import EuclidAuto.L_extensionunique
import EuclidAuto.L_fiveline
import EuclidAuto.L_oncircle
import EuclidAuto.PropIII_07B_NC
import EuclidAuto.PropIII_07Bhelper
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper3» (J E D G H K A F : 𝕄) (h1 : CI J E E D) (h2 : NE E G) (h3 : ON G J) (h4 : ON H J) (h5 : ON K J) (h6 : NE G H) (h7 : BE A E D) (h8 : ON A J) (h9 : ON D J) (h10 : BE E F D) (h11 : EE F G F H) (h12 : EE F K F H) (h13 : NC A D G) (h14 : NC A D H) (h15 : NE K H) :
    K = G := by
  have h16 : NC A D K := «proposition:III.07B-NC» J E D K H A F h1 h5 h4 h15 h7 h8 h9 h10 h12 h14
  have h19 : BE A E F := «axiom:innertransitivity» A E D F h7 h10
  have h23 : NE E H := «lemma:centernotoncircle» J E E D H h1 h4
  have h25 : ¬(CR A G H D) := «proposition:III.07Bhelper» J E D A F G H h1 h7 h19 h3 h4 h8 h6 h11 (by bk)
  have h28 : ¬(CR G A H D) := by
    intro h26
    have h27 : CR A G H D := («lemma:crossflip» G A H D h26).1
    exact h25 h27
  have h30 : ¬(CR A H G D) := «proposition:III.07Bhelper» J E D A F H G h1 h7 h19 h4 h3 h8 (by bk) (by bk) (by bk)
  have h33 : ¬(CR G D A H) := by
    intro h31
    have h32 : CR A H G D := «lemma:crosssymmetric» G D A H h31
    exact h30 h32
  have h223 : K = G := by
    have hf : (NE K G) → False := by
      intro h34
      have h35 : ¬(CR A K H D) := «proposition:III.07Bhelper» J E D A F K H h1 h7 h19 h5 h4 h8 h15 h12 (by bk)
      have h36 : EE E G E D := «lemma:oncircle» J E E D G h1 (by bk) h3
      have h37 : EE E A E D := «lemma:oncircle» J E E D A h1 (by bk) h8
      have h39 : EE E H E D := «lemma:oncircle» J E E D H h1 (by bk) h4
      have h41 : EE E G E H := «lemma:congruencetransitive» E G E D E H h36 (by bk)
      have h48 : NE E G := «lemma:centernotoncircle» J E E D G h1 h3
      have h49 : EE E G E A := «lemma:congruencetransitive» E G E D E A h36 (by bk)
      have h50 : CR G H A D := «postulate:cyclicquad» E G A H D h49 h41 h36 (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h48 h33 h28
      obtain ⟨Q, h52⟩ := id h50
      have h55 : CO A Q D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A Q D by bk)))))
      have h56 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h57 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
      have h59 : CO E F D := «lemma:collinear4» A E F D h57 h56 (by bk)
      have h65 : CO D Q E := «lemma:collinear4» A D Q E (by bk) (by bk) (by bk)
      have h69 : CO D Q F := «lemma:collinear4» E D Q F (by bk) (by bk) (by bk)
      have h73 : CO E Q F := «lemma:collinear4» D E Q F (by bk) (by bk) (by bk)
      have h86 : EE Q G Q H := «lemma:fiveline» E Q F E Q F G H (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
      have h90 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inl h19)))
      have h93 : EE A G A H := «lemma:fiveline» E A F E A F G H h90 (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
      have h105 : RR G Q A := ⟨H, (show BE G Q H by bk), (show EE G Q H Q by bk), (show EE G A H A by bk), (show NE Q A by bk)⟩
      have h106 : RR H Q A := ⟨G, (show BE H Q G by bk), (show EE H Q G Q by bk), (show EE H A G A by bk), (show NE Q A by bk)⟩
      have h108 : ¬(CR A K H D) := «proposition:III.07Bhelper» J E D A F K H h1 h7 h19 h5 h4 h8 h15 h12 (by bk)
      have h111 : ¬(CR H D A K) := by
        intro h109
        have h110 : CR A K H D := «lemma:crosssymmetric» H D A K h109
        exact h35 h110
      have h115 : ¬(CR A H K D) := «proposition:III.07Bhelper» J E D A F H K h1 h7 h19 h4 h5 h8 (by bk) (by bk) (by bk)
      have h118 : ¬(CR H A K D) := by
        intro h116
        have h117 : CR A H K D := («lemma:crossflip» H A K D h116).1
        exact h115 h117
      have h123 : EE E H E A := «lemma:congruencetransitive» E H E D E A (by bk) (by bk)
      have h124 : EE E K E D := «lemma:oncircle» J E E D K h1 (by bk) h5
      have h126 : EE E H E K := «lemma:congruencetransitive» E H E D E K (by bk) (by bk)
      have h135 : CR H K A D := «postulate:cyclicquad» E H A K D h123 h126 (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h111 h118
      have h136 : CR K H A D := («lemma:crossflip» H K A D h135).1
      obtain ⟨S, h140⟩ := id h136
      have h143 : CO A S D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A S D by bk)))))
      have h144 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h145 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
      have h147 : CO E F D := «lemma:collinear4» A E F D h145 h144 (by bk)
      have h153 : CO D S E := «lemma:collinear4» A D S E (by bk) (by bk) (by bk)
      have h157 : CO D S F := «lemma:collinear4» E D S F (by bk) (by bk) (by bk)
      have h161 : CO E S F := «lemma:collinear4» D E S F (by bk) (by bk) (by bk)
      have h164 : EE E K E D := «lemma:oncircle» J E E D K h1 (by bk) h5
      have h166 : EE E K E H := «lemma:congruencetransitive» E K E D E H h164 (by bk)
      have h174 : EE S K S H := «lemma:fiveline» E S F E S F K H (by bk) (by bk) (by bk) h166 (by bk) (by bk) (by bk)
      have h176 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inl h19)))
      have h179 : EE A K A H := «lemma:fiveline» E A F E A F K H h176 (by bk) (by bk) h166 (by bk) (by bk) (by bk)
      have h191 : RR K S A := ⟨H, (show BE K S H by bk), (show EE K S H S by bk), (show EE K A H A by bk), (show NE S A by bk)⟩
      have h192 : RR H S A := ⟨K, (show BE H S K by bk), (show EE H S K S by bk), (show EE H A K A by bk), (show NE S A by bk)⟩
      have h195 : RR A Q H := «lemma:8.2» H Q A (by bk)
      have h196 : RR A S H := «lemma:8.2» H S A h192
      have h198 : CO A Q D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A Q D by bk)))))
      have h200 : CO A S D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A S D by bk)))))
      have h203 : CO A Q S := «lemma:collinear4» D A Q S (by bk) (by bk) (by bk)
      have h204 : Q = S := «lemma:droppedperpendicularunique» A Q H S h195 h196 h203
      have h206 : BE H Q K := by have hr := (show BE H S K by bk); subst h204; exact hr
      have h208 : EE H Q K Q := by have hr := (show EE H S K S by bk); subst h204; exact hr
      have h213 : EE G Q K Q := «lemma:congruencetransitive» G Q H Q K Q (by bk) h208
      have h220 : G = K := «lemma:extensionunique» H Q G K (by bk) (by bk) (by bk)
      exact (show NE K G by bk) (show K = G by bk)
    exact Classical.byContradiction hf
  exact h223

end Euclid
