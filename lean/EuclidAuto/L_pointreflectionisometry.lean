import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extensionunique
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop03
import EuclidAuto.Prop04
import EuclidAuto.Prop15
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:pointreflectionisometry» (A B C P Q : 𝕄) (h1 : MI A B C) (h2 : MI P B Q) (h3 : NE A P) :
    EE A P C Q := by
  have h4 : (BE A B C) ∧ (EE A B B C) := h1
  have h5 : (BE P B Q) ∧ (EE P B B Q) := h2
  have h145 : EE A P C Q := by
    have hor : (CO A B P) ∨ (NC A B P) := Classical.byCases (fun h : CO A B P => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
    rcases hor with h11 | h136
    · have h12 : (A = B) ∨ (A = P) ∨ (B = P) ∨ (BE B A P) ∨ (BE A B P) ∨ (BE A P B) := h11
      have h134 : EE A P C Q := by
        rcases h12 with h14 | h20 | h25 | h31 | h65 | h100
        · have h18 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h15
              have h16 : BE A B C := h1.1
              exact (show NE A B by bk) h14
            exact Classical.byContradiction hf
          exact h18
        · have h23 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h21
              exact (show NE A P by bk) h20
            exact Classical.byContradiction hf
          exact h23
        · have h29 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h26
              exact (show NE B P by bk) h25
            exact Classical.byContradiction hf
          exact h29
        · have h36 : EE Q B B P := («lemma:doublereverse» P B B Q (by bk)).1
          have h38 : EE B A C B := («lemma:doublereverse» B C A B (by bk)).1
          have h39 : LT C B B P := ⟨A, h31, h38⟩
          have h41 : LT C B B Q := «lemma:lessthancongruence» C B B P B Q h39 (by bk)
          have h42 : EE C B B C := «cn:equalityreverse» C B
          have h43 : LT B C B Q := «lemma:lessthancongruence2» C B B Q B C h41 h42
          obtain ⟨H, h46⟩ := «proposition:03» B C B Q B Q h43 (by bk)
          have h49 : RA B Q H := «lemma:ray4» B H Q (Or.inl (show BE B H Q by bk)) (by bk)
          have h52 : BE P B C := «lemma:3.7a» P A B C (by bk) (by bk)
          have h55 : RA B C Q := ⟨P, (show BE P B Q by bk), h52⟩
          have h56 : RA B Q C := «lemma:ray5» B C Q h55
          have h58 : C = H := «lemma:layoffunique» B Q C H h56 h49 (by bk)
          have h59 : BE B C Q := by have hr := (show BE B H Q by bk); subst h58; exact hr
          have h63 : EE A P C Q := «lemma:differenceofparts» B A B C P Q (by bk) (by bk) (by bk) h59
          exact h63
        · have h98 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h67
              have h75 : ¬(BE B P C) := by
                intro h68
                have h70 : BE C B Q := «lemma:3.7a» C P B Q (by bk) (by bk)
                have h74 : EE A P C Q := «cn:sumofparts» A B C B P Q (by bk) (by bk) h65 h70
                exact h67 h74
              have h84 : ¬(BE B C P) := by
                intro h76
                have h77 : BE A B P := «lemma:3.7b» A B C P (by bk) h76
                have h79 : BE Q B C := «axiom:innertransitivity» Q B P C (by bk) h76
                have h83 : EE A P C Q := «cn:sumofparts» A B C B P Q (by bk) (by bk) h77 (by bk)
                exact h67 h83
              have h85 : P = C := «lemma:outerconnectivity» A B P C h65 (by bk) h75 h84
              have h87 : EE A B B P := by have hr := (show EE A B B C by bk); subst h85; exact hr
              have h89 : EE A B B Q := «lemma:congruencetransitive» A B B P B Q h87 (by bk)
              have h91 : BE P B A := by have hr := (show BE C B A by bk); subst h85; exact hr
              have h94 : Q = A := «lemma:extensionunique» P B Q A (by bk) h91 (by bk)
              have h95 : EE A C C A := «cn:equalityreverse» A C
              have h96 : EE A P C A := by subst h85; exact h95
              have h97 : EE A P C Q := by subst h94; exact h96
              exact h67 h97
            exact Classical.byContradiction hf
          exact h98
        · have h105 : EE C B B A := («lemma:doublereverse» A B B C (by bk)).1
          have h108 : EE B P Q B := («lemma:doublereverse» B Q P B (by bk)).1
          have h109 : LT Q B B A := ⟨P, (show BE B P A by bk), h108⟩
          have h111 : LT Q B B C := «lemma:lessthancongruence» Q B B A B C h109 (by bk)
          have h112 : EE Q B B Q := «cn:equalityreverse» Q B
          have h113 : LT B Q B C := «lemma:lessthancongruence2» Q B B C B Q h111 h112
          obtain ⟨H, h116⟩ := «proposition:03» B Q B C B C h113 (by bk)
          have h120 : BE P B C := «lemma:3.6a» A P B C h100 (by bk)
          have h123 : RA B C Q := ⟨P, (show BE P B Q by bk), h120⟩
          have h124 : RA B C H := «lemma:ray4» B H C (Or.inl (show BE B H C by bk)) (by bk)
          have h126 : Q = H := «lemma:layoffunique» B C Q H h123 h124 (by bk)
          have h127 : BE B Q C := by have hr := (show BE B H C by bk); subst h126; exact hr
          have h131 : EE P A Q C := «lemma:differenceofparts» B P B Q A C (by bk) (by bk) (by bk) h127
          exact (show EE A P C Q by bk)
      exact h134
    · have h137 : EA A B P Q B C := («proposition:15» A B C P Q (by bk) (by bk) h136).1
      have h138 : NC Q B C := «lemma:equalanglesNC» A B P Q B C h137
      have h140 : EA A B P C B Q := «lemma:equalanglestransitive» A B P Q B C C B Q h137 (by bk)
      have h143 : EE A P C Q := («proposition:04» B A B C P Q (by bk) (by bk) h140).1
      exact h143
  exact h145

end Euclid
