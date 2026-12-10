import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_centerunique
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_localextension
import EuclidAuto.L_outsidecircle
import EuclidAuto.L_togethersplit
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop20
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.12» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TX J K A) :
    BE F A G := by
  obtain ⟨M, p, q, N, r, s, h4⟩ := id h3
  have h10 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := (show CT J K A by bk)
  have h14 : M = F := «lemma:centerunique» J M p q F P Q (by bk) h1
  have h15 : N = G := «lemma:centerunique» K N r s G R S (by bk) h2
  have h16 : OC F K := by have hr := (show OC M K by bk); subst h14; exact hr
  have h17 : OC G J := by have hr := (show OC N J by bk); subst h15; exact hr
  have h18 : NE F A := «lemma:centernotoncircle» J F P Q A h1 (by bk)
  have h19 : NE G A := «lemma:centernotoncircle» K G R S A h2 (by bk)
  have h21 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 (by bk)
  have h22 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 (by bk)
  have h23 : NE P Q := «axiom:nocollapse» F A P Q h18 h21
  have h24 : NE R S := «axiom:nocollapse» G A R S h19 h22
  have h25 : LT R S G F := «lemma:outsidecircle» K G R S F h2 h24 h16
  have h26 : LT P Q F G := «lemma:outsidecircle» J F P Q G h1 h23 h17
  obtain ⟨D, h27⟩ := id h25
  have h30 : ON D K := ⟨R, S, G, h2, (show EE G D R S by bk), h24⟩
  obtain ⟨H, h31⟩ := id h26
  obtain ⟨E, h35⟩ := «lemma:localextension» F G A (by bk) h19
  have h38 : EE G E R S := «lemma:congruencetransitive» G E G A R S (by bk) h22
  have h39 : ON E K := ⟨R, S, G, h2, h38, h24⟩
  have h40 : BE F H E := «lemma:3.6b» F H G E (by bk) (by bk)
  have h41 : OC E J := ⟨H, F, P, Q, h1, h40, (show EE F H P Q by bk)⟩
  have h72 : BE F A G := by
    have hf : (¬(BE F A G)) → False := by
      intro h42
      have h50 : ¬(BE A F G) := by
        intro h43
        have h46 : LT G F G A := ⟨F, (show BE G F A by bk), (show EE G F G F by bk)⟩
        have h48 : LT G A G F := «lemma:lessthancongruence2» R S G F G A h25 (by bk)
        have h49 : ¬(LT G F G A) := «lemma:trichotomy2» G A G F h48
        exact h49 h46
      have h57 : ¬(BE F G A) := by
        intro h51
        have h53 : LT F G F A := ⟨G, h51, (show EE F G F G by bk)⟩
        have h55 : LT F A F G := «lemma:lessthancongruence2» P Q F G F A h26 (by bk)
        have h56 : ¬(LT F G F A) := «lemma:trichotomy2» F A F G h55
        exact h56 h53
      have h58 : NC F A G := ⟨h18, (show NE F G by bk), (show NE A G by bk), h42, h57, h50⟩
      have h60 : TR A G F := (show NC A G F by bk)
      have h61 : TG G A A F G F := «proposition:20» A G F h60
      have h63 : EE G A G D := «lemma:congruencetransitive» G A R S G D h22 (by bk)
      have h64 : LT D F A F := «lemma:togethersplit» G A F D h61 h63 (by bk) h19
      have h65 : EE D F F D := «cn:equalityreverse» D F
      have h66 : LT F D A F := «lemma:lessthancongruence2» D F A F F D h64 h65
      have h68 : LT F D P Q := «lemma:lessthancongruence» F D A F P Q h66 (by bk)
      have h69 : IC D J := ⟨F, P, Q, h1, Or.inr (h68)⟩
      have h70 : CC K J := ⟨D, E, h30, h39, h69, h41⟩
      exact (show ¬(CC K J) by bk) h70
    exact Classical.byContradiction hf
  exact h72

end Euclid
