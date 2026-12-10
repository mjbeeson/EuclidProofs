import EuclidLean.Basic
import EuclidLean.L_altitudebisectsbase
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_interior5
import EuclidLean.L_lessthancongruence
import EuclidLean.L_midpointunique
import EuclidLean.L_radiiequal

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.14A» (J E P Q A B C D F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A F B) (h7 : BE C G D) (h8 : RR A F E) (h9 : RR C G E) (h10 : EE A B C D) :
    EE E F E G := by
  have h11 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h12 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 h4 h5
  have h13 : EE A E B E := («lemma:congruenceflip» E A E B h11).1
  have h14 : EE C E D E := («lemma:congruenceflip» E C E D h12).1
  have h15 : MI A F B := «lemma:altitudebisectsbase» A F B E h6 h13 h8
  have h16 : MI C G D := «lemma:altitudebisectsbase» C G D E h7 h14 h9
  have h17 : EE A F F B := h15.2
  have h18 : EE C G G D := h16.2
  have h19 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 h4
  have h20 : EE A E C E := («lemma:congruenceflip» E A E C h19).1
  have h21 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 h3 h5
  have h22 : EE B E D E := («lemma:congruenceflip» E B E D h21).1
  have h23 : EE A F A F := «cn:congruencereflexive» A F
  have h24 : LT A F A B := ⟨F, h6, h23⟩
  have h25 : LT A F C D := «lemma:lessthancongruence» A F A B C D h24 h10
  obtain ⟨H, h26⟩ := id h25
  have h27 : BE C H D := h26.1
  have h28 : EE C H A F := h26.2
  have h29 : EE A F C H := «lemma:congruencesymmetric» C H A F h28
  have h30 : EE F B H D := «lemma:differenceofparts» A F C H B D h29 h10 h6 h27
  have h31 : EE C H F B := «lemma:congruencetransitive» C H A F F B h28 h17
  have h32 : EE C H H D := «lemma:congruencetransitive» C H F B H D h31 h30
  have h33 : MI C H D := ⟨h27, h32⟩
  have h34 : H = G := «lemma:midpointunique» C H D G h33 h16
  have h35 : EE A F C G := by subst h34; exact h29
  have h36 : EE F B G D := by subst h34; exact h30
  have h37 : EE F E G E := «lemma:interior5» A F B C G D E E h6 h7 h35 h36 h20 h22
  have h38 : EE E F E G := («lemma:congruenceflip» F E G E h37).1
  exact h38

end Euclid
