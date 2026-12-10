import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_insidenoton
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_oncircle
import EuclidLean.L_ondiameter
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_07C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07B-NC» (J E D K H A F : 𝕄) (h1 : CI J E E D) (h2 : ON K J) (h3 : ON H J) (h4 : NE K H) (h5 : BE A E D) (h6 : ON A J) (h7 : ON D J) (h8 : BE E F D) (h9 : EE F K F H) (h10 : NC A D H) :
    NC A D K := by
  have h11 : NE E D := («lemma:betweennotequal» A E D h5).1
  have h82 : NC A D K := by
    have hf : (CO A D K) → False := by
      intro h12
      have h13 : (A = D) ∨ (A = K) ∨ (D = K) ∨ (BE D A K) ∨ (BE A D K) ∨ (BE A K D) := h12
      have h81 : NC A D K := by
        rcases h13 with h15 | h20 | h32 | h42 | h60 | h72
        · have h18 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h16
              have h17 : NE A D := («lemma:betweennotequal» A E D h5).2.2
              exact h17 h15
            exact nc_of_not_co hf
          exact h18
        · have h21 : K = A := «lemma:equalitysymmetric» A K h20
          have h22 : EE F K F H := h9
          have h23 : EE F A F H := by subst h20; exact h9
          have h24 : EE F H F A := «lemma:congruencesymmetric» F A F H h23
          have h25 : (LT F H F A) ∧ (LT F D F H) ∧ (LT F D F A) := «proposition:III.07C» J E D A F H h1 h5 h8 h6 h3 h10
          have h26 : LT F H F A := h25.1
          have h27 : LT F A F A := «lemma:lessthancongruence2» F H F A F A h26 h24
          have h30 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h28
              have h29 : ¬(LT F A F A) := «lemma:trichotomy2» F A F A h27
              exact h29 h27
            exact nc_of_not_co hf
          exact h30
        · have h33 : LT F D F H := («proposition:III.07C» J E D A F H h1 h5 h8 h6 h3 h10).2.1
          have h34 : EE F K F H := h9
          have h35 : EE F D F H := by subst h32; exact h9
          have h36 : EE F H F D := «lemma:congruencesymmetric» F D F H h35
          have h37 : LT F H F H := «lemma:lessthancongruence2» F D F H F H h33 h35
          have h40 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h38
              have h39 : ¬(LT F H F H) := «lemma:trichotomy2» F H F H h37
              exact h39 h37
            exact nc_of_not_co hf
          exact h40
        · have h43 : BE K A D := «axiom:betweennesssymmetry» D A K h42
          have h44 : BE A E D := h5
          have h45 : BE K A E := «axiom:innertransitivity» K A D E h43 h44
          have h46 : BE E A K := «axiom:betweennesssymmetry» K A E h45
          have h47 : EE E A E A := «cn:congruencereflexive» E A
          have h48 : LT E A E K := ⟨A, h46, h47⟩
          have h50 : EE E A E D := «lemma:oncircle» J E E D A h1 h11 h6
          have h51 : EE E D E A := «lemma:congruencesymmetric» E A E D h50
          have h52 : LT E D E K := «lemma:lessthancongruence2» E A E K E D h48 h50
          have h53 : EE E K E D := «lemma:oncircle» J E E D K h1 h11 h2
          have h54 : EE E D E K := «lemma:congruencesymmetric» E K E D h53
          have h55 : LT E K E K := «lemma:lessthancongruence2» E D E K E K h52 h54
          have h58 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h56
              have h57 : ¬(LT E K E K) := «lemma:trichotomy2» E K E K h55
              exact h57 h55
            exact nc_of_not_co hf
          exact h58
        · have h61 : BE A E D := h5
          have h62 : BE E D K := «lemma:3.6a» A E D K h61 h60
          have h63 : EE E D E D := «cn:congruencereflexive» E D
          have h64 : LT E D E K := ⟨D, h62, h63⟩
          have h65 : EE E K E D := «lemma:oncircle» J E E D K h1 h11 h2
          have h66 : EE E D E K := «lemma:congruencesymmetric» E K E D h65
          have h67 : LT E K E K := «lemma:lessthancongruence2» E D E K E K h64 h66
          have h70 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h68
              have h69 : ¬(LT E K E K) := «lemma:trichotomy2» E K E K h67
              exact h69 h67
            exact nc_of_not_co hf
          exact h70
        · have h73 : EE E A E D := «lemma:oncircle» J E E D A h1 h11 h6
          have h74 : EE E D E D := «cn:congruencereflexive» E D
          have h75 : IC K J := «lemma:ondiameter» J E E D A D K h1 h73 h74 h5 h72
          have h76 : ¬(ON K J) := «lemma:insidenoton» J E E D K h1 h75 h11
          have h79 : NC A D K := by
            have hf : (CO A D K) → False := by
              intro h77
              have h78 : ON K J := h2
              exact h76 h78
            exact nc_of_not_co hf
          exact h79
      exact nc_co_false h81 h12
    exact nc_of_not_co hf
  exact h82

end Euclid
