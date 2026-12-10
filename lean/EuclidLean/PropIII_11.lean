import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_NCorder
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthantransitive
import EuclidLean.L_localextension
import EuclidLean.L_together
import EuclidLean.Prop20

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.11» (J F P Q K G R S A : 𝕄) (h1 : CI J F P Q) (h2 : CI K G R S) (h3 : TI K J A) (h4 : NE F G) :
    BE F G A := by
  obtain ⟨M, h5⟩ := id h3
  have h6 : CT K J A := h5.1
  have h7 : ON M K := h5.2.1
  have h8 : IC M J := h5.2.2
  have h9 : (ON A K) ∧ (ON A J) ∧ (¬(CC K J)) ∧ (¬(CC J K)) := h6
  have h10 : ON A K := h9.1
  have h11 : ON A J := h9.2.1
  have h12 : ¬(CC K J) := h9.2.2.1
  have h13 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h11
  have h14 : NE G A := «lemma:centernotoncircle» K G R S A h2 h10
  have h15 : NE A G := «lemma:inequalitysymmetric» G A h14
  obtain ⟨D, h16⟩ := «lemma:localextension» F G A h4 h14
  have h17 : BE F G D := h16.1
  have h18 : EE G D G A := h16.2
  have h19 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h11
  have h20 : EE G A R S := «axiom:circle-center-radius» K G R S A h2 h10
  have h21 : NE R S := «axiom:nocollapse» G A R S h14 h20
  have h22 : EE G D R S := «lemma:congruencetransitive» G D G A R S h18 h20
  have h23 : EE G D A G := («lemma:congruenceflip» G D G A h18).2.2
  have h24 : ON D K := ⟨R, S, G, h2, h22, h21⟩
  have h28 : ¬(OC D J) := by
    intro h25
    have h26 : CC K J := ⟨M, D, h7, h24, h8, h25⟩
    have h27 : ¬(CC K J) := h9.2.2.1
    exact h27 h26
  have h69 : BE F G A := by
    have hf : (¬(BE F G A)) → False := by
      intro h29
      have h50 : ¬(BE G F A) := by
        intro h30
        have h31 : BE A F G := «axiom:betweennesssymmetry» G F A h30
        have h32 : EE A F A F := «cn:congruencereflexive» A F
        have h33 : LT A F A G := ⟨F, h31, h32⟩
        have h34 : BE D G F := «axiom:betweennesssymmetry» F G D h17
        have h35 : EE D G D G := «cn:congruencereflexive» D G
        have h36 : LT D G D F := ⟨G, h34, h35⟩
        have h37 : EE A G G D := «lemma:congruencesymmetric» G D A G h23
        have h38 : EE A G D G := («lemma:congruenceflip» A G G D h37).2.2
        have h39 : LT A F D G := «lemma:lessthancongruence» A F A G D G h33 h38
        have h40 : LT A F D F := «lemma:lessthantransitive» A F D G D F h39 h36
        have h41 : EE D F F D := «cn:equalityreverse» D F
        have h42 : LT A F F D := «lemma:lessthancongruence» A F D F F D h40 h41
        obtain ⟨H, h43⟩ := id h42
        have h44 : BE F H D := h43.1
        have h45 : EE F H A F := h43.2
        have h46 : EE F H F A := («lemma:congruenceflip» F H A F h45).2.2
        have h47 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q h46 h19
        have h48 : OC D J := ⟨H, F, P, Q, h1, h44, h47⟩
        have h49 : ¬(OC D J) := h28
        exact h49 h48
      have h55 : ¬(BE F A G) := by
        intro h51
        have h52 : BE F A D := «lemma:3.6b» F A G D h51 h17
        have h53 : OC D J := ⟨A, F, P, Q, h1, h52, h19⟩
        have h54 : ¬(OC D J) := h28
        exact h54 h53
      have h56 : NC F G A := ⟨h4, h13, h14, h29, h55, h50⟩
      have h57 : NC G F A := («lemma:NCorder» F G A h56).1
      have h58 : TR G F A := h57
      have h59 : TG F G G A F A := «proposition:20» G F A h58
      have h60 : EE F G F G := «cn:congruencereflexive» F G
      have h61 : EE F A F A := «cn:congruencereflexive» F A
      have h62 : LT F A F D := («lemma:together» F G G A F A F G D F A h59 h60 h18 h17 h61).1
      obtain ⟨H, h63⟩ := id h62
      have h64 : BE F H D := h63.1
      have h65 : EE F H F A := h63.2
      have h66 : EE F H P Q := «lemma:congruencetransitive» F H F A P Q h65 h19
      have h67 : OC D J := ⟨H, F, P, Q, h1, h64, h66⟩
      have h68 : ¬(OC D J) := h28
      exact h68 h67
    exact Classical.byContradiction hf
  exact h69

end Euclid
