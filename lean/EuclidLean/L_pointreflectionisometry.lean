import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_7a
import EuclidLean.L_3_7b
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_differenceofparts
import EuclidLean.L_doublereverse
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extensionunique
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_outerconnectivity
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.Prop03
import EuclidLean.Prop04
import EuclidLean.Prop15

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:pointreflectionisometry» (A B C P Q : 𝕄) (h1 : MI A B C) (h2 : MI P B Q) (h3 : NE A P) :
    EE A P C Q := by
  have h4 : (BE A B C) ∧ (EE A B B C) := h1
  have h5 : (BE P B Q) ∧ (EE P B B Q) := h2
  have h6 : BE A B C := h4.1
  have h7 : EE A B B C := h4.2
  have h8 : BE P B Q := h5.1
  have h9 : EE P B B Q := h5.2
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
              have h17 : NE A B := («lemma:betweennotequal» A B C h16).2.1
              exact h17 h14
            exact Classical.byContradiction hf
          exact h18
        · have h23 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h21
              have h22 : NE A P := h3
              exact h22 h20
            exact Classical.byContradiction hf
          exact h23
        · have h29 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h26
              have h27 : NE P B := («lemma:betweennotequal» P B Q h8).2.1
              have h28 : NE B P := «lemma:inequalitysymmetric» P B h27
              exact h28 h25
            exact Classical.byContradiction hf
          exact h29
        · have h32 : EE P B B Q := h5.2
          have h33 : EE A B B C := h4.2
          have h34 : EE B C A B := «lemma:congruencesymmetric» A B B C h33
          have h35 : EE B C B A := («lemma:congruenceflip» B C A B h34).2.2
          have h36 : EE Q B B P := («lemma:doublereverse» P B B Q h32).1
          have h37 : EE B Q B P := («lemma:congruenceflip» Q B B P h36).2.1
          have h38 : EE B A C B := («lemma:doublereverse» B C A B h34).1
          have h39 : LT C B B P := ⟨A, h31, h38⟩
          have h40 : EE B P B Q := «lemma:congruencesymmetric» B Q B P h37
          have h41 : LT C B B Q := «lemma:lessthancongruence» C B B P B Q h39 h40
          have h42 : EE C B B C := «cn:equalityreverse» C B
          have h43 : LT B C B Q := «lemma:lessthancongruence2» C B B Q B C h41 h42
          have h44 : EE B Q B Q := «cn:congruencereflexive» B Q
          have h45 : NE B Q := («lemma:betweennotequal» P B Q h8).1
          obtain ⟨H, h46⟩ := «proposition:03» B C B Q B Q h43 h44
          have h47 : BE B H Q := h46.1
          have h48 : EE B H B C := h46.2
          have h49 : RA B Q H := «lemma:ray4» B H Q (Or.inl h47) h45
          have h50 : BE P A B := «axiom:betweennesssymmetry» B A P h31
          have h51 : BE A B C := h4.1
          have h52 : BE P B C := «lemma:3.7a» P A B C h50 h51
          have h53 : BE P B Q := h5.1
          have h54 : (BE P B C) ∧ (BE P B Q) := ⟨h52, h8⟩
          have h55 : RA B C Q := ⟨P, h53, h52⟩
          have h56 : RA B Q C := «lemma:ray5» B C Q h55
          have h57 : EE B C B H := «lemma:congruencesymmetric» B H B C h48
          have h58 : C = H := «lemma:layoffunique» B Q C H h56 h49 h57
          have h59 : BE B C Q := by subst h58; exact h47
          have h60 : BE B A P := «axiom:betweennesssymmetry» P A B h50
          have h61 : EE B A B C := «lemma:congruencesymmetric» B C B A h35
          have h62 : EE B P B Q := h40
          have h63 : EE A P C Q := «lemma:differenceofparts» B A B C P Q h61 h62 h60 h59
          exact h63
        · have h66 : BE P B Q := h5.1
          have h98 : EE A P C Q := by
            have hf : (¬(EE A P C Q)) → False := by
              intro h67
              have h75 : ¬(BE B P C) := by
                intro h68
                have h69 : BE C P B := «axiom:betweennesssymmetry» B P C h68
                have h70 : BE C B Q := «lemma:3.7a» C P B Q h69 h66
                have h71 : EE A B C B := («lemma:congruenceflip» A B B C h7).2.2
                have h72 : EE A B C B := h71
                have h73 : EE B P B Q := («lemma:congruenceflip» P B B Q h9).2.1
                have h74 : EE A P C Q := «cn:sumofparts» A B C B P Q h72 h73 h65 h70
                exact h67 h74
              have h84 : ¬(BE B C P) := by
                intro h76
                have h77 : BE A B P := «lemma:3.7b» A B C P h6 h76
                have h78 : BE Q B P := «axiom:betweennesssymmetry» P B Q h66
                have h79 : BE Q B C := «axiom:innertransitivity» Q B P C h78 h76
                have h80 : BE C B Q := «axiom:betweennesssymmetry» Q B C h79
                have h81 : EE A B C B := («lemma:congruenceflip» A B B C h7).2.2
                have h82 : EE B P B Q := («lemma:congruenceflip» P B B Q h9).2.1
                have h83 : EE A P C Q := «cn:sumofparts» A B C B P Q h81 h82 h77 h80
                exact h67 h83
              have h85 : P = C := «lemma:outerconnectivity» A B P C h65 h6 h75 h84
              have h86 : EE A B B C := h4.2
              have h87 : EE A B B P := by subst h85; exact h7
              have h88 : EE B P B Q := («lemma:congruenceflip» P B B Q h9).2.1
              have h89 : EE A B B Q := «lemma:congruencetransitive» A B B P B Q h87 h88
              have h90 : BE C B A := «axiom:betweennesssymmetry» A B C h6
              have h91 : BE P B A := by subst h85; exact h90
              have h92 : EE B Q A B := «lemma:congruencesymmetric» A B B Q h89
              have h93 : EE B Q B A := («lemma:congruenceflip» B Q A B h92).2.2
              have h94 : Q = A := «lemma:extensionunique» P B Q A h66 h91 h93
              have h95 : EE A C C A := «cn:equalityreverse» A C
              have h96 : EE A P C A := by subst h85; exact h95
              have h97 : EE A P C Q := by subst h94; exact h96
              exact h67 h97
            exact Classical.byContradiction hf
          exact h98
        · have h101 : EE A B B C := h4.2
          have h102 : EE P B B Q := h5.2
          have h103 : EE B Q P B := «lemma:congruencesymmetric» P B B Q h102
          have h104 : EE B Q B P := («lemma:congruenceflip» B Q P B h103).2.2
          have h105 : EE C B B A := («lemma:doublereverse» A B B C h101).1
          have h106 : EE B C B A := («lemma:congruenceflip» C B B A h105).2.1
          have h107 : BE B P A := «axiom:betweennesssymmetry» A P B h100
          have h108 : EE B P Q B := («lemma:doublereverse» B Q P B h103).1
          have h109 : LT Q B B A := ⟨P, h107, h108⟩
          have h110 : EE B A B C := «lemma:congruencesymmetric» B C B A h106
          have h111 : LT Q B B C := «lemma:lessthancongruence» Q B B A B C h109 h110
          have h112 : EE Q B B Q := «cn:equalityreverse» Q B
          have h113 : LT B Q B C := «lemma:lessthancongruence2» Q B B C B Q h111 h112
          have h114 : EE B C B C := «cn:congruencereflexive» B C
          have h115 : NE B C := («lemma:betweennotequal» A B C h6).1
          obtain ⟨H, h116⟩ := «proposition:03» B Q B C B C h113 h114
          have h117 : BE B H C := h116.1
          have h118 : EE B H B Q := h116.2
          have h119 : BE A B C := h4.1
          have h120 : BE P B C := «lemma:3.6a» A P B C h100 h119
          have h121 : BE P B Q := h5.1
          have h122 : (BE P B C) ∧ (BE P B Q) := ⟨h120, h8⟩
          have h123 : RA B C Q := ⟨P, h121, h120⟩
          have h124 : RA B C H := «lemma:ray4» B H C (Or.inl h117) h115
          have h125 : EE B Q B H := «lemma:congruencesymmetric» B H B Q h118
          have h126 : Q = H := «lemma:layoffunique» B C Q H h123 h124 h125
          have h127 : BE B Q C := by subst h126; exact h117
          have h128 : BE B P A := «axiom:betweennesssymmetry» A P B h100
          have h129 : EE B P B Q := «lemma:congruencesymmetric» B Q B P h104
          have h130 : EE B A B C := h110
          have h131 : EE P A Q C := «lemma:differenceofparts» B P B Q A C h129 h130 h128 h127
          have h132 : EE A P C Q := («lemma:congruenceflip» P A Q C h131).1
          exact h132
      exact h134
    · have h137 : EA A B P Q B C := («proposition:15» A B C P Q h6 h8 h136).1
      have h138 : NC Q B C := «lemma:equalanglesNC» A B P Q B C h137
      have h139 : EA Q B C C B Q := «lemma:ABCequalsCBA» Q B C h138
      have h140 : EA A B P C B Q := «lemma:equalanglestransitive» A B P Q B C C B Q h137 h139
      have h141 : EE B A B C := («lemma:congruenceflip» A B B C h7).2.1
      have h142 : EE B P B Q := («lemma:congruenceflip» P B B Q h9).2.1
      have h143 : EE A P C Q := («proposition:04» B A B C P Q h141 h142 h140).1
      exact h143
  exact h145

end Euclid
