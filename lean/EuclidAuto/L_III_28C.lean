import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_31A
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.28C» (J G P Q M H B C K E F L : 𝕄) (h1 : CI J G P Q) (h2 : CI M H P Q) (h3 : ON B J) (h4 : ON C J) (h5 : ON K J) (h6 : ON E M) (h7 : ON F M) (h8 : ON L M) (h9 : EE B C E F) (h10 : CO B C G) (h11 : NC B C K) (h12 : NC E F L) :
    ES B K C E L F := by
  have h14 : NE G B := «lemma:centernotoncircle» J G P Q B h1 h3
  have h15 : EE G B P Q := «axiom:circle-center-radius» J G P Q B h1 h3
  have h16 : NE P Q := «axiom:nocollapse» G B P Q h14 h15
  have h19 : IC G J := ⟨G, P, Q, h1, Or.inl (show G = G by bk)⟩
  have h20 : BE B G C := «lemma:III.02converse» J G P Q B C G h1 h16 h3 h4 (by bk) h10 h19
  have h24 : RR B K C := «lemma:III.31A» J G P Q K B C h1 h5 h3 h4 h20 (by bk) (by bk)
  have h25 : EE G C P Q := «axiom:circle-center-radius» J G P Q C h1 h4
  have h26 : EE H E P Q := «axiom:circle-center-radius» M H P Q E h2 h6
  have h27 : EE H F P Q := «axiom:circle-center-radius» M H P Q F h2 h7
  have h29 : EE G B H E := «lemma:congruencetransitive» G B P Q H E h15 (by bk)
  have h31 : EE G C H F := «lemma:congruencetransitive» G C P Q H F h25 (by bk)
  have h48 : CO E F H := by
    have hf : (NC E F H) → False := by
      intro h33
      have h35 : TR H E F := (show NC H E F by bk)
      have h36 : TG E H H F E F := «proposition:20» H E F h35
      obtain ⟨x, h37⟩ := id h36
      have h42 : EE G C H x := «lemma:congruencetransitive» G C H F H x h31 (by bk)
      have h43 : EE B C E x := «cn:sumofparts» B G E H C x (by bk) h42 h20 (by bk)
      have h45 : LT E F B C := «lemma:lessthancongruence» E F E x B C (by bk) (by bk)
      have h46 : LT E F E F := «lemma:lessthancongruence» E F B C E F h45 h9
      have h47 : ¬(LT E F E F) := «lemma:trichotomy2» E F E F h46
      exact h47 h46
    exact co_of_not_nc hf
  have h49 : NE H E := «lemma:centernotoncircle» M H P Q E h2 h6
  have h52 : IC H M := ⟨H, P, Q, h2, Or.inl (show H = H by bk)⟩
  have h54 : BE E H F := «lemma:III.02converse» M H P Q E F H h2 h16 h6 h7 (by bk) h48 h52
  have h58 : RR E L F := «lemma:III.31A» M H P Q L E F h2 h8 h6 h7 h54 (by bk) (by bk)
  have h59 : EA B K C E L F := «lemma:Euclid4» B K C E L F h24 h58
  have h61 : ES B K C E L F := ⟨J, G, P, Q, M, H, P, Q, h1, h3, h5, h4, h2, h6, h8, h7, (show EE P Q P Q by bk), h9, h59⟩
  exact h61

end Euclid
