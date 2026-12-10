import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_altitudebisectsbase
import EuclidAuto.L_circleNC
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_radiiequal
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.14B» (J E P Q A B C D F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A F B) (h7 : BE C G D) (h8 : RR A F E) (h9 : RR C G E) (h10 : EE E F E G) :
    EE A B C D := by
  have h11 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h12 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 h4 h5
  have h15 : MI A F B := «lemma:altitudebisectsbase» A F B E h6 (by bk) h8
  have h16 : MI C G D := «lemma:altitudebisectsbase» C G D E h7 (by bk) h9
  have h17 : EE A F F B := h15.2
  have h18 : EE C G G D := h16.2
  have h19 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 h4
  have h21 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 h3 h5
  obtain ⟨H, h26⟩ := «lemma:extension» D G F A (by bk) (by bk)
  have h33 : CO D G H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D G H by bk)))))
  have h34 : CO D G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D G C by bk)))))
  have h35 : CO G H C := «lemma:collinear4» D G H C h33 h34 (by bk)
  have h37 : RR H G E := «lemma:collinearright» C G E H h9 (by bk) (by bk)
  have h38 : EA A F E H G E := «lemma:Euclid4» A F E H G E h8 h37
  have h41 : EE A E H E := («proposition:04» F A G H E E (by bk) (by bk) h38).1
  have h43 : EE H E C E := «lemma:congruencetransitive» H E A E C E (by bk) (by bk)
  have h45 : EE E H E D := «lemma:congruencetransitive» E H E C E D (by bk) h12
  have h47 : NC H G E := «lemma:rightangleNC» H G E h37
  have h56 : H = C := by
    have hf : (NE H C) → False := by
      intro h49
      have h50 : NC H C D := «lemma:circleNC» E H C D (by bk) h45 (by bk) h49 (by bk) (by bk)
      have h54 : CO D H C := «lemma:collinear4» G D H C (by bk) (by bk) (by bk)
      exact nc_co_false h50 (show CO H C D by bk)
    exact Classical.byContradiction hf
  have h57 : EE G C F A := by have hr := (show EE G H F A by bk); subst h56; exact hr
  have h61 : EE F B C G := «lemma:congruencetransitive» F B A F C G (by bk) (by bk)
  have h62 : EE F B G D := «lemma:congruencetransitive» F B C G G D h61 h18
  have h63 : EE A B C D := «cn:sumofparts» A F C G B D (by bk) h62 h6 h7
  exact h63

end Euclid
