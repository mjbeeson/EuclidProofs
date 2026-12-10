import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_localextension
import EuclidAuto.L_together
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.11» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TI K J A) (h4 : NE F G) :
    BE F G A := by
  obtain ⟨M, h5⟩ := id h3
  have h9 : (ON A K) ∧ (ON A J) ∧ (¬(CC K J)) ∧ (¬(CC J K)) := (show CT K J A by bk)
  have h13 : NE F A := «lemma:centernotoncircle» J F P Q A h1 (by bk)
  have h14 : NE G A := «lemma:centernotoncircle» K G R S A h2 (by bk)
  obtain ⟨D, h16⟩ := «lemma:localextension» F G A h4 h14
  have h19 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 (by bk)
  have h20 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 (by bk)
  have h21 : NE R S := «axiom:nocollapse» G A R S h14 h20
  have h22 : EE G D R S := «lemma:congruencetransitive» G D G A R S (by bk) h20
  have h24 : ON D K := ⟨R, S, G, h2, h22, h21⟩
  have h28 : ¬(OC D J) := by
    intro h25
    have h26 : CC K J := ⟨M, D, (show ON M K by bk), h24, (show IC M J by bk), h25⟩
    exact (show ¬(CC K J) by bk) h26
  have h69 : BE F G A := by
    have hf : (¬(BE F G A)) → False := by
      intro h29
      have h50 : ¬(BE G F A) := by
        intro h30
        have h33 : LT A F A G := ⟨F, (show BE A F G by bk), (show EE A F A F by bk)⟩
        have h36 : LT D G D F := ⟨G, (show BE D G F by bk), (show EE D G D G by bk)⟩
        have h39 : LT A F D G := «lemma:lessthancongruence» A F A G D G h33 (by bk)
        have h40 : LT A F D F := «lemma:lessthantransitive» A F D G D F h39 h36
        have h41 : EE D F F D := «cn:equalityreverse» D F
        have h42 : LT A F F D := «lemma:lessthancongruence» A F D F F D h40 h41
        obtain ⟨H, h43⟩ := id h42
        have h47 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q (by bk) h19
        have h48 : OC D J := ⟨H, F, P, Q, h1, (show BE F H D by bk), h47⟩
        exact (show ¬(OC D J) by bk) h48
      have h55 : ¬(BE F A G) := by
        intro h51
        have h52 : BE F A D := «lemma:3.6b» F A G D h51 (by bk)
        have h53 : OC D J := ⟨A, F, P, Q, h1, h52, h19⟩
        exact (show ¬(OC D J) by bk) h53
      have h56 : NC F G A := ⟨h4, h13, h14, h29, h55, h50⟩
      have h58 : TR G F A := (show NC G F A by bk)
      have h59 : TG F G G A F A := «proposition:20» G F A h58
      have h62 : LT F A F D := («lemma:together» F G G A F A F G D F A h59 (by bk) (by bk) (by bk) (by bk)).1
      obtain ⟨H, h63⟩ := id h62
      have h66 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q (by bk) h19
      have h67 : OC D J := ⟨H, F, P, Q, h1, (show BE F H D by bk), h66⟩
      exact (show ¬(OC D J) by bk) h67
    exact Classical.byContradiction hf
  exact h69

end Euclid
