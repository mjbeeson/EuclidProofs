import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_centerunique
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_localextension
import EuclidLean.L_outsidecircle
import EuclidLean.L_togethersplit
import EuclidLean.L_trichotomy2
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.12» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TX J K A) :
    BE F A G := by
  obtain ⟨M, p, q, N, r, s, h4⟩ := id h3
  have h5 : CT J K A := h4.1
  have h6 : CI J M p q := h4.2.1
  have h7 : CI K N r s := h4.2.2.1
  have h8 : OC M K := h4.2.2.2.1
  have h9 : OC N J := h4.2.2.2.2
  have h10 : (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J)) := h5
  have h11 : ON A J := h10.1
  have h12 : ON A K := h10.2.1
  have h13 : ¬(CC K J) := h10.2.2.2
  have h14 : M = F := «lemma:centerunique» J M p q F P Q h6 h1
  have h15 : N = G := «lemma:centerunique» K N r s G R S h7 h2
  have h16 : OC F K := by subst h14; exact h8
  have h17 : OC G J := by subst h15; exact h9
  have h18 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h11
  have h19 : NE G A := «lemma:centernotoncircle» K G R S A h2 h12
  have h20 : NE A G := «lemma:inequalitysymmetric» G A h19
  have h21 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h11
  have h22 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 h12
  have h23 : NE P Q := «axiom:nocollapse» F A P Q h18 h21
  have h24 : NE R S := «axiom:nocollapse» G A R S h19 h22
  have h25 : LT R S G F := «lemma:outsidecircle» K G R S F h2 h24 h16
  have h26 : LT P Q F G := «lemma:outsidecircle» J F P Q G h1 h23 h17
  obtain ⟨D, h27⟩ := id h25
  have h28 : BE G D F := h27.1
  have h29 : EE G D R S := h27.2
  have h30 : ON D K := ⟨R, S, G, h2, h29, h24⟩
  obtain ⟨H, h31⟩ := id h26
  have h32 : BE F H G := h31.1
  have h33 : EE F H P Q := h31.2
  have h34 : NE F G := («lemma:betweennotequal» F H G h32).2.2
  obtain ⟨E, h35⟩ := «lemma:localextension» F G A h34 h19
  have h36 : BE F G E := h35.1
  have h37 : EE G E G A := h35.2
  have h38 : EE G E R S := «lemma:congruencetransitive» G E G A R S h37 h22
  have h39 : ON E K := ⟨R, S, G, h2, h38, h24⟩
  have h40 : BE F H E := «lemma:3.6b» F H G E h32 h36
  have h41 : OC E J := ⟨H, F, P, Q, h1, h40, h33⟩
  have h72 : BE F A G := by
    have hf : (¬(BE F A G)) → False := by
      intro h42
      have h50 : ¬(BE A F G) := by
        intro h43
        have h44 : BE G F A := «axiom:betweennesssymmetry» A F G h43
        have h45 : EE G F G F := «cn:congruencereflexive» G F
        have h46 : LT G F G A := ⟨F, h44, h45⟩
        have h47 : EE R S G A := «lemma:congruencesymmetric» G A R S h22
        have h48 : LT G A G F := «lemma:lessthancongruence2» R S G F G A h25 h47
        have h49 : ¬(LT G F G A) := «lemma:trichotomy2» G A G F h48
        exact h49 h46
      have h57 : ¬(BE F G A) := by
        intro h51
        have h52 : EE F G F G := «cn:congruencereflexive» F G
        have h53 : LT F G F A := ⟨G, h51, h52⟩
        have h54 : EE P Q F A := «lemma:congruencesymmetric» F A P Q h21
        have h55 : LT F A F G := «lemma:lessthancongruence2» P Q F G F A h26 h54
        have h56 : ¬(LT F G F A) := «lemma:trichotomy2» F A F G h55
        exact h56 h53
      have h58 : NC F A G := ⟨h18, h34, h20, h42, h57, h50⟩
      have h59 : NC A G F := («lemma:NCorder» F A G h58).2.1
      have h60 : TR A G F := h59
      have h61 : TG G A A F G F := «proposition:20» A G F h60
      have h62 : EE R S G D := «lemma:congruencesymmetric» G D R S h29
      have h63 : EE G A G D := «lemma:congruencetransitive» G A R S G D h22 h62
      have h64 : LT D F A F := «lemma:togethersplit» G A F D h61 h63 h28 h19
      have h65 : EE D F F D := «cn:equalityreverse» D F
      have h66 : LT F D A F := «lemma:lessthancongruence2» D F A F F D h64 h65
      have h67 : EE A F P Q := («lemma:congruenceflip» F A P Q h21).2.1
      have h68 : LT F D P Q := «lemma:lessthancongruence» F D A F P Q h66 h67
      have h69 : IC D J := ⟨F, P, Q, h1, Or.inr (h68)⟩
      have h70 : CC K J := ⟨D, E, h30, h39, h69, h41⟩
      have h71 : ¬(CC K J) := h10.2.2.2
      exact h71 h70
    exact Classical.byContradiction hf
  exact h72

end Euclid
