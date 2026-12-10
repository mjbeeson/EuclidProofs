import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_erectedperpendicularunique
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray1
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_samesidecollinear
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.01» (J G P Q A B D C E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : NE A B) (h5 : MI A D B) (h6 : ON C J) (h7 : ON E J) (h8 : PA C E A B D) (h9 : SS C G A B) (h10 : MI C F E) (h11 : BE C D E) :
    G = F := by
  have h12 : (BE A D B) ∧ (EE A D D B) := h5
  have h15 : (BE C F E) ∧ (EE C F F E) := h10
  have h23 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h24 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h25 : EE G E P Q := «axiom:circle-center-radius» J G P Q E h1 h7
  have h26 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h28 : EE G A G B := «lemma:congruencetransitive» G A P Q G B h26 (by bk)
  have h35 : EE G A G B := «lemma:congruencetransitive» G A P Q G B h26 (by bk)
  obtain ⟨H, h37⟩ := id h8
  have h41 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h6
  have h42 : EE G E P Q := «axiom:circle-center-radius» J G P Q E h1 h7
  have h44 : EE G C G E := «lemma:congruencetransitive» G C P Q G E h41 (by bk)
  have h47 : RR C D H := «lemma:8.2» H D C (by bk)
  obtain ⟨v1_X, h48'⟩ := id h47
  have h48 : NE D H := h48'.2.2.2
  have h51 : CO B D H := «lemma:collinear4» A B D H (by bk) (by bk) (by bk)
  have h55 : RR B D C := «lemma:collinearright» H D C B (by bk) (by bk) (by bk)
  have h69 : NE D G := by
    intro h56
    have h58 : SS C D A B := by subst h56; exact h9
    have h61 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D B by bk)))))
    obtain ⟨v2_X, v3_U, v4_V, h63'⟩ := id h58
    have h63 : NC A B C := h63'.2.2.2.2.1
    have h64 : OS C A B E := ⟨D, (show BE C D E by bk), (show CO A B D by bk), h63⟩
    have h65 : OS D A B E := «lemma:planeseparation» D C A B E (by bk) h64
    obtain ⟨v5_X, h66'⟩ := id h65
    have h66 : NC A B D := h66'.2.2
    have h67 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D B by bk)))))
    exact nc_co_false h66 (show CO A B D by bk)
  have h70 : RR B D G := ⟨A, (show BE B D A by bk), (show EE B D A D by bk), (show EE B G A G by bk), h69⟩
  have h73 : CO A D B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A D B by bk)))))
  have h77 : SS C G B D := «lemma:samesidecollinear» C G B A D (by bk) (by bk) (by bk)
  have h79 : RA D G C := «lemma:erectedperpendicularunique» B D G C h70 (by bk) (by bk)
  have h80 : (BE D C G) ∨ (G = C) ∨ (BE D G C) := «lemma:ray1» D G C h79
  have h94 : CO C D G := by
    rcases h80 with h82 | h86 | h90
    · have h83 : CO D C G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h82))))
      exact (show CO C D G by bk)
    · have h87 : CO G C D := Or.inl h86
      exact (show CO C D G by bk)
    · have h91 : CO D G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h90))))
      exact (show CO C D G by bk)
  have h97 : NC H D C := «lemma:rightangleNC» H D C (by bk)
  have h99 : CO D G E := «lemma:collinear4» C D G E h94 (by bk) (by bk)
  have h101 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F E by bk)))))
  have h105 : CO E F D := «lemma:collinear4» C E F D (by bk) (by bk) (by bk)
  have h121 : CO E F G := by
    have hor : (NE D E) ∨ (D = E) := Classical.byCases (fun h : NE D E => Or.inl h) (fun h => Or.inr (Classical.byContradiction h))
    rcases hor with h108 | h112
    · have h109 : CO E G F := «lemma:collinear4» D E G F (by bk) (by bk) h108
      exact (show CO E F G by bk)
    · have h114 : CO C E G := by subst h112; exact h94
      have h115 : CO C F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F E by bk)))))
      have h118 : CO E G F := «lemma:collinear4» C E G F h114 (by bk) (by bk)
      exact (show CO E F G by bk)
  have h122 : RR G D B := «lemma:8.2» B D G h70
  have h123 : RR B D C := «lemma:collinearright» H D C B (by bk) (by bk) (by bk)
  have h124 : RR C D B := «lemma:8.2» B D C h123
  have h136 : G = F := by
    have hf : (NE G F) → False := by
      intro h125
      have h131 : EE G E G C := «lemma:congruencetransitive» G E P Q G C (by bk) (by bk)
      have h134 : RR E F G := ⟨C, (show BE E F C by bk), (show EE E F C F by bk), (show EE E G C G by bk), (show NE F G by bk)⟩
      have h135 : NC E F G := «lemma:rightangleNC» E F G h134
      exact nc_co_false h135 h121
    exact Classical.byContradiction hf
  exact h136

end Euclid
