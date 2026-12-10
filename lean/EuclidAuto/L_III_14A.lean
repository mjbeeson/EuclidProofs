import EuclidAuto.Basic
import EuclidAuto.L_altitudebisectsbase
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_interior5
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_midpointunique
import EuclidAuto.L_radiiequal
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.14A» (J E P Q A B C D F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A F B) (h7 : BE C G D) (h8 : RR A F E) (h9 : RR C G E) (h10 : EE A B C D) :
    EE E F E G := by
  have h11 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h12 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 h4 h5
  have h15 : MI A F B := «lemma:altitudebisectsbase» A F B E h6 (by bk) h8
  have h16 : MI C G D := «lemma:altitudebisectsbase» C G D E h7 (by bk) h9
  have h17 : EE A F F B := h15.2
  have h18 : EE C G G D := h16.2
  have h19 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 h4
  have h21 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 h3 h5
  have h24 : LT A F A B := ⟨F, h6, (show EE A F A F by bk)⟩
  have h25 : LT A F C D := «lemma:lessthancongruence» A F A B C D h24 h10
  obtain ⟨H, h26⟩ := id h25
  have h30 : EE F B H D := «lemma:differenceofparts» A F C H B D (by bk) h10 h6 (by bk)
  have h31 : EE C H F B := «lemma:congruencetransitive» C H A F F B (by bk) h17
  have h32 : EE C H H D := «lemma:congruencetransitive» C H F B H D h31 h30
  have h33 : MI C H D := ⟨(show BE C H D by bk), h32⟩
  have h34 : H = G := «lemma:midpointunique» C H D G h33 h16
  have h35 : EE A F C G := by have hr := (show EE A F C H by bk); subst h34; exact hr
  have h36 : EE F B G D := by subst h34; exact h30
  have h37 : EE F E G E := «lemma:interior5» A F B C G D E E h6 h7 h35 h36 (by bk) (by bk)
  exact (show EE E F E G by bk)

end Euclid
