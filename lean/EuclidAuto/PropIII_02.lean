import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_collinearmidpoint
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ondiameter
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop05
import EuclidAuto.Prop16
import EuclidAuto.Prop19
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.02» (J D P Q A B E : 𝕄) (h1 : CI J D P Q) (h2 : ON A J) (h3 : ON B J) (h4 : BE A E B) :
    IC E J := by
  have h5 : EE D A D B := «lemma:radiiequal» J D P Q A B h1 h2 h3
  have h8 : IC D J := ⟨D, P, Q, h1, Or.inl (show D = D by bk)⟩
  have h147 : IC E J := by
    have hor : (E = D) ∨ (NE E D) := Classical.byCases (fun h : E = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h10 | h14
    · have h12 : IC E J := by subst h10; exact h8
      exact h12
    · obtain ⟨F, C, h15⟩ := «postulate:line-circle» J D P Q D E h1 h8 h14
      have h145 : IC E J := by
        have hor : (NC D A B) ∨ (CO D A B) := Classical.byCases (fun h : NC D A B => Or.inl h) (fun h => Or.inr (co_of_not_nc h))
        rcases hor with h22 | h135
        · have h23 : TR D A B := h22
          have h24 : IS D A B := ⟨h23, h5⟩
          have h25 : EA D A B D B A := «proposition:05» D A B h24
          have h31 : RA A B E := «lemma:ray4» A E B (Or.inl h4) (by bk)
          have h32 : RA B A E := «lemma:ray4» B E A (Or.inl (show BE B E A by bk)) (by bk)
          have h36 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
          have h37 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
          have h40 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
          have h41 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
          have h42 : EA D A B D B E := «lemma:equalangleshelper» D A B D B A D E h25 h40 h32
          have h44 : EA D B E D A E := «lemma:equalangleshelper» D B E D A B D E (by bk) h41 h31
          have h46 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
          have h48 : CO A B A := Or.inr (Or.inl (show A = A by bk))
          have h49 : NC A E D := «lemma:NChelper» A B D A E (by bk) h48 (by bk) (by bk)
          have h51 : TR D A E := (show NC D A E by bk)
          have h52 : AO E A D D E B := («proposition:16» D A E B h51 h4).2
          have h54 : AO D A E D E B := «lemma:angleorderrespectscongruence2» E A D D E B D A E h52 (by bk)
          have h55 : AO D B E D E B := «lemma:angleorderrespectscongruence2» D A E D E B D B E h54 h44
          have h56 : NC D B E := «lemma:equalanglesNC» D A B D B E h42
          have h59 : AO E B D D E B := «lemma:angleorderrespectscongruence2» D B E D E B E B D h55 (by bk)
          have h63 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
          have h65 : NC E B D := «lemma:NChelper» A B D E B (by bk) (by bk) h63 (by bk)
          have h67 : TR D E B := (show NC D E B by bk)
          have h68 : LT D E D B := «proposition:19» D E B h67 h59
          have h69 : EE D B D F := «lemma:radiiequal» J D P Q B F h1 h3 (by bk)
          have h70 : LT D E D F := «lemma:lessthancongruence» D E D B D F h68 h69
          have h75 : ¬(BE D F E) := by
            intro h71
            have h73 : LT D F D E := ⟨F, h71, (show EE D F D F by bk)⟩
            have h74 : ¬(LT D E D F) := «lemma:trichotomy2» D F D E h73
            exact h74 h70
          have h81 : NE F E := by
            intro h76
            have h78 : EE D E D F := by have hr := (show EE D E D E by bk); subst h76; exact hr
            have h79 : LT D F D F := «lemma:lessthancongruence2» D E D F D F h70 h78
            have h80 : ¬(LT D F D F) := «lemma:trichotomy2» D F D F h79
            exact h80 h79
          have h85 : (E = D) ∨ (E = F) ∨ (D = F) ∨ (BE D E F) ∨ (BE E D F) ∨ (BE E F D) := (show CO E D F by bk)
          have h133 : IC E J := by
            rcases h85 with h88 | h93 | h98 | h103 | h113 | h127
            · have h91 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h89
                  exact (show NE E D by bk) h88
                exact Classical.byContradiction hf
              exact h91
            · have h96 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h94
                  exact (show NE E F by bk) h93
                exact Classical.byContradiction hf
              exact h96
            · have h101 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h99
                  exact (show NE D F by bk) h98
                exact Classical.byContradiction hf
              exact h101
            · have h105 : EE D F P Q := «axiom:circle-center-radius» J D P Q F h1 (by bk)
              have h108 : LT D E D F := ⟨E, h103, (show EE D E D E by bk)⟩
              have h110 : LT D E P Q := «lemma:lessthancongruence» D E D F P Q h108 (by bk)
              have h111 : IC E J := ⟨D, P, Q, h1, Or.inr (h110)⟩
              exact h111
            · have h119 : BE D E F := by
                have hf : (¬(BE D E F)) → False := by
                  intro h116
                  have h117 : E = F := «lemma:outerconnectivity» C D E F (by bk) (by bk) h116 h75
                  exact (show NE E F by bk) h117
                exact Classical.byContradiction hf
              have h122 : BE E D E := «lemma:3.6a» F E D E (by bk) (by bk)
              have h125 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h123
                  have h124 : ¬(BE E D E) := «axiom:betweennessidentity» E D
                  exact h124 h122
                exact Classical.byContradiction hf
              exact h125
            · have h131 : IC E J := by
                have hf : (¬(IC E J)) → False := by
                  intro h129
                  exact (show ¬(BE D F E) by bk) (show BE D F E by bk)
                exact Classical.byContradiction hf
              exact h131
          exact h133
        · have h139 : BE A D B := («lemma:collinearmidpoint» A B D (by bk) (by bk) (by bk)).1
          have h141 : EE D B P Q := «axiom:circle-center-radius» J D P Q B h1 h3
          have h142 : EE D A P Q := «axiom:circle-center-radius» J D P Q A h1 h2
          have h143 : IC E J := «lemma:ondiameter» J D P Q A B E h1 h142 h141 h139 (by bk)
          exact h143
      exact h145
  exact h147

end Euclid
