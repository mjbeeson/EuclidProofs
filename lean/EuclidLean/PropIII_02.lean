import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearmidpoint
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ondiameter
import EuclidLean.L_outerconnectivity
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_trichotomy2
import EuclidLean.Prop05
import EuclidLean.Prop16
import EuclidLean.Prop19

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.02» (J D P Q A B E : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A E B) :
    IC E J := by
  have h5 : EE D A D B := «lemma:radiiequal» J D P Q A B h1 h2 h3
  have h6 : BE B E A := «axiom:betweennesssymmetry» A E B h4
  have h7 : D = D := «cn:equalityreflexive» D
  have h8 : IC D J := ⟨D, P, Q, h1, Or.inl h7⟩
  have h147 : IC E J := by
    have hor : (E = D) ∨ (NE E D) := Classical.byCases (fun h : E = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h10 | h14
    · have h11 : D = E := «lemma:equalitysymmetric» E D h10
      have h12 : IC E J := by subst h10; exact h8
      exact h12
    · obtain ⟨F, C, h15⟩ := «postulate:line-circle» J D P Q D E h1 h8 h14
      have h16 : CO E D F := h15.1
      have h17 : BE E D C := h15.2.1
      have h18 : ON F J := h15.2.2.1
      have h19 : ON C J := h15.2.2.2.1
      have h20 : BE F D C := h15.2.2.2.2
      have h145 : IC E J := by
        have hor : (NC D A B) ∨ (CO D A B) := Classical.byCases (fun h : NC D A B => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
        rcases hor with h22 | h135
        · have h23 : TR D A B := h22
          have h24 : IS D A B := ⟨h23, h5⟩
          have h25 : EA D A B D B A := «proposition:05» D A B h24
          have h26 : NE A E := («lemma:betweennotequal» A E B h4).2.1
          have h27 : NE E B := («lemma:betweennotequal» A E B h4).1
          have h28 : NE B E := «lemma:inequalitysymmetric» E B h27
          have h29 : NE A B := («lemma:betweennotequal» A E B h4).2.2
          have h30 : NE B A := «lemma:inequalitysymmetric» A B h29
          have h31 : RA A B E := «lemma:ray4» A E B (Or.inl h4) h29
          have h32 : RA B A E := «lemma:ray4» B E A (Or.inl h6) h30
          have h33 : A = A := «cn:equalityreflexive» A
          have h34 : B = B := «cn:equalityreflexive» B
          have h35 : D = D := «cn:equalityreflexive» D
          have h36 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h33)) h30
          have h37 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h34)) h29
          have h38 : NE B D := («lemma:NCdistinct» D A B h22).2.2.2.2.2
          have h39 : NE A D := («lemma:NCdistinct» D A B h22).2.2.2.1
          have h40 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h35)) h38
          have h41 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h35)) h39
          have h42 : EA D A B D B E := «lemma:equalangleshelper» D A B D B A D E h25 h40 h32
          have h43 : EA D B E D A B := «lemma:equalanglessymmetric» D A B D B E h42
          have h44 : EA D B E D A E := «lemma:equalangleshelper» D B E D A B D E h43 h41 h31
          have h45 : NC A B D := («lemma:NCorder» D A B h22).2.1
          have h46 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          have h47 : CO A B E := («lemma:collinearorder» A E B h46).2.2.2.1
          have h48 : CO A B A := Or.inr (Or.inl h33)
          have h49 : NC A E D := «lemma:NChelper» A B D A E h45 h48 h47 h26
          have h50 : NC D A E := («lemma:NCorder» A E D h49).2.2.1
          have h51 : TR D A E := h50
          have h52 : AO E A D D E B := («proposition:16» D A E B h51 h4).2
          have h53 : EA D A E E A D := «lemma:ABCequalsCBA» D A E h50
          have h54 : AO D A E D E B := «lemma:angleorderrespectscongruence2» E A D D E B D A E h52 h53
          have h55 : AO D B E D E B := «lemma:angleorderrespectscongruence2» D A E D E B D B E h54 h44
          have h56 : NC D B E := «lemma:equalanglesNC» D A B D B E h42
          have h57 : NC E B D := («lemma:NCorder» D B E h56).2.2.2.2
          have h58 : EA E B D D B E := «lemma:ABCequalsCBA» E B D h57
          have h59 : AO E B D D E B := «lemma:angleorderrespectscongruence2» D B E D E B E B D h55 h58
          have h60 : NC A B D := («lemma:NCorder» D A B h22).2.1
          have h61 : CO A B E := («lemma:collinearorder» A E B h46).2.2.2.1
          have h62 : B = B := «cn:equalityreflexive» B
          have h63 : CO A B B := Or.inr (Or.inr (Or.inl h62))
          have h64 : NE E B := («lemma:betweennotequal» A E B h4).1
          have h65 : NC E B D := «lemma:NChelper» A B D E B h60 h61 h63 h64
          have h66 : NC D E B := («lemma:NCorder» E B D h65).2.2.1
          have h67 : TR D E B := h66
          have h68 : LT D E D B := «proposition:19» D E B h67 h59
          have h69 : EE D B D F := «lemma:radiiequal» J D P Q B F h1 h3 h18
          have h70 : LT D E D F := «lemma:lessthancongruence» D E D B D F h68 h69
          have h75 : ¬(BE D F E) := by
            intro h71
            have h72 : EE D F D F := «cn:congruencereflexive» D F
            have h73 : LT D F D E := ⟨F, h71, h72⟩
            have h74 : ¬(LT D E D F) := «lemma:trichotomy2» D F D E h73
            exact h74 h70
          have h81 : NE F E := by
            intro h76
            have h77 : EE D E D E := «cn:congruencereflexive» D E
            have h78 : EE D E D F := by subst h76; exact h77
            have h79 : LT D F D F := «lemma:lessthancongruence2» D E D F D F h70 h78
            have h80 : ¬(LT D F D F) := «lemma:trichotomy2» D F D F h79
            exact h80 h79
          have h82 : CO E D F := h15.1
          have h83 : BE F D C := h15.2.2.2.2
          have h84 : BE E D C := h15.2.1
          have h85 : (E = D) ∨ (E = F) ∨ (D = F) ∨ (BE D E F) ∨ (BE E D F) ∨ (BE E F D) := h82
          have h86 : NE F D := («lemma:betweennotequal» F D C h83).2.1
          have h133 : IC E J := by
            rcases h85 with h88 | h93 | h98 | h103 | h113 | h127
            · have h91 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h89
                  have h90 : NE E D := («lemma:betweennotequal» E D C h84).2.1
                  exact h90 h88
                exact Classical.byContradiction hf
              exact h91
            · have h96 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h94
                  have h95 : NE E F := «lemma:inequalitysymmetric» F E h81
                  exact h95 h93
                exact Classical.byContradiction hf
              exact h96
            · have h101 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h99
                  have h100 : NE D F := «lemma:inequalitysymmetric» F D h86
                  exact h100 h98
                exact Classical.byContradiction hf
              exact h101
            · have h104 : EE D E D E := «cn:congruencereflexive» D E
              have h105 : EE D F P Q := «axiom:circle-center-radius» J D P Q F h1 h18
              have h106 : (BE D E F) ∧ (EE D F P Q) ∧ (EE D E D E) := ⟨h103, h105, h104⟩
              have h107 : EE D E D E := «cn:congruencereflexive» D E
              have h108 : LT D E D F := ⟨E, h103, h107⟩
              have h109 : EE D F P Q := h105
              have h110 : LT D E P Q := «lemma:lessthancongruence» D E D F P Q h108 h109
              have h111 : IC E J := ⟨D, P, Q, h1, Or.inr (h110)⟩
              exact h111
            · have h114 : BE C D F := «axiom:betweennesssymmetry» F D C h83
              have h115 : BE C D E := «axiom:betweennesssymmetry» E D C h84
              have h119 : BE D E F := by
                have hf : (¬(BE D E F)) → False := by
                  intro h116
                  have h117 : E = F := «lemma:outerconnectivity» C D E F h115 h114 h116 h75
                  have h118 : NE E F := («lemma:betweennotequal» E D F h113).2.2
                  exact h118 h117
                exact Classical.byContradiction hf
              have h120 : BE F E D := «axiom:betweennesssymmetry» D E F h119
              have h121 : BE F D E := «axiom:betweennesssymmetry» E D F h113
              have h122 : BE E D E := «lemma:3.6a» F E D E h120 h121
              have h125 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h123
                  have h124 : ¬(BE E D E) := «axiom:betweennessidentity» E D
                  exact h124 h122
                exact Classical.byContradiction hf
              exact h125
            · have h128 : BE D F E := «axiom:betweennesssymmetry» E F D h127
              have h131 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h129
                  have h130 : ¬(BE D F E) := h75
                  exact h130 h128
                exact Classical.byContradiction hf
              exact h131
          exact h133
        · have h136 : CO A B D := («lemma:collinearorder» D A B h135).2.1
          have h137 : NE A B := («lemma:betweennotequal» A E B h4).2.2
          have h138 : EE A D D B := («lemma:congruenceflip» D A D B h5).2.1
          have h139 : BE A D B := («lemma:collinearmidpoint» A B D h136 h137 h138).1
          have h140 : BE A E B := h4
          have h141 : EE D B P Q := «axiom:circle-center-radius» J D P Q B h1 h3
          have h142 : EE D A P Q := «axiom:circle-center-radius» J D P Q A h1 h2
          have h143 : IC E J := «lemma:ondiameter» J D P Q A B E h1 h142 h141 h139 h140
          exact h143
      exact h145
  exact h147

end Euclid
