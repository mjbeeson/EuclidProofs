import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_02converse
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_midpointunique
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_twosides
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.04» (J F A B C D E : 𝕄) (h1 : CI J F F A) (h2 : EE F A F B) (h3 : EE F A F C) (h4 : EE F A F D) (h5 : CU A C B D E) (h6 : MI A E C) (h7 : MI B E D) :
    E = F := by
  have h8 : BE A E C := h5.1
  have h9 : BE B E D := h5.2.1
  have h10 : NC A C B := h5.2.2.1
  have h11 : NC A C D := h5.2.2.2
  have h14 : EE A E E C := h6.2
  have h15 : EE B E E D := h7.2
  have h16 : EE E D D E := «cn:equalityreverse» E D
  have h17 : EE B E D E := «lemma:congruencetransitive» B E E D D E h15 h16
  have h18 : EE E C C E := «cn:equalityreverse» E C
  have h19 : EE A E C E := «lemma:congruencetransitive» A E E C C E h14 h18
  have h366 : E = F := by
    have hf : (NE E F) → False := by
      intro h20
      have h65 : NC A C F := by
        have hf : (CO A C F) → False := by
          intro h21
          have h22 : (A = C) ∨ (A = F) ∨ (C = F) ∨ (BE C A F) ∨ (BE A C F) ∨ (BE A F C) := h21
          have h64 : E = F := by
            rcases h22 with h24 | h29 | h38 | h46 | h52 | h59
            · have h27 : E = F := by
                have hf : (NE E F) → False := by
                  intro h25
                  exact (show NE A C by bk) h24
                exact Classical.byContradiction hf
              exact h27
            · have h36 : E = F := by
                have hf : (NE E F) → False := by
                  intro h30
                  have h31 : EE A A A C := by subst h29; exact h3
                  have h34 : NE A A := «axiom:nocollapse» A C A A (by bk) (by bk)
                  exact h34 (show A = A by bk)
                exact Classical.byContradiction hf
              exact h36
            · have h44 : E = F := by
                have hf : (NE E F) → False := by
                  intro h39
                  have h40 : EE C A C C := by subst h38; exact h3
                  have h42 : NE C C := «axiom:nocollapse» C A C C (by bk) h40
                  exact h42 (show C = C by bk)
                exact Classical.byContradiction hf
              exact h44
            · have h50 : E = F := by
                have hf : (NE E F) → False := by
                  intro h47
                  have h49 : ¬(EE F A F C) := «lemma:partnotequalwhole» F A C (by bk)
                  exact h49 h3
                exact Classical.byContradiction hf
              exact h50
            · have h57 : E = F := by
                have hf : (NE E F) → False := by
                  intro h53
                  have h56 : ¬(EE F C F A) := «lemma:partnotequalwhole» F C A (by bk)
                  exact h56 (show EE F C F A by bk)
                exact Classical.byContradiction hf
              exact h57
            · have h61 : MI A F C := ⟨h59, (show EE A F F C by bk)⟩
              have h62 : E = F := «lemma:midpointunique» A E C F h6 h61
              exact h62
          exact h20 h64
        exact nc_of_not_co hf
      have h67 : EE F B F D := «lemma:congruencetransitive» F B F A F D (by bk) h4
      have h69 : EE F D F B := «lemma:congruencetransitive» F D F A F B (by bk) h2
      have h113 : NC B D F := by
        have hf : (CO B D F) → False := by
          intro h73
          have h74 : (B = D) ∨ (B = F) ∨ (D = F) ∨ (BE D B F) ∨ (BE B D F) ∨ (BE B F D) := h73
          have h112 : E = F := by
            rcases h74 with h76 | h81 | h88 | h95 | h101 | h107
            · have h79 : E = F := by
                have hf : (NE E F) → False := by
                  intro h77
                  exact (show NE B D by bk) h76
                exact Classical.byContradiction hf
              exact h79
            · have h86 : E = F := by
                have hf : (NE E F) → False := by
                  intro h82
                  have h83 : EE B A B B := by subst h81; exact h2
                  have h84 : NE B B := «axiom:nocollapse» B A B B (by bk) h83
                  exact h84 (show B = B by bk)
                exact Classical.byContradiction hf
              exact h86
            · have h93 : E = F := by
                have hf : (NE E F) → False := by
                  intro h89
                  have h90 : EE D A D D := by subst h88; exact h4
                  have h91 : NE D D := «axiom:nocollapse» D A D D (by bk) h90
                  exact h91 (show D = D by bk)
                exact Classical.byContradiction hf
              exact h93
            · have h99 : E = F := by
                have hf : (NE E F) → False := by
                  intro h96
                  have h98 : ¬(EE F B F D) := «lemma:partnotequalwhole» F B D (by bk)
                  exact h98 h67
                exact Classical.byContradiction hf
              exact h99
            · have h105 : E = F := by
                have hf : (NE E F) → False := by
                  intro h102
                  have h104 : ¬(EE F D F B) := «lemma:partnotequalwhole» F D B (by bk)
                  exact h104 h69
                exact Classical.byContradiction hf
              exact h105
            · have h109 : MI B F D := ⟨h107, (show EE B F F D by bk)⟩
              have h110 : E = F := «lemma:midpointunique» B E D F h7 h109
              exact h110
          exact h20 h112
        exact nc_of_not_co hf
      have h115 : EE F B F D := «cn:congruencetransitive» F A F B F D h2 h4
      have h118 : RR B E F := ⟨D, h9, h17, (show EE B F D F by bk), h20⟩
      have h119 : RR A E F := ⟨C, h8, h19, (show EE A F C F by bk), h20⟩
      have h123 : RR D E F := ⟨B, (show BE D E B by bk), (show EE D E B E by bk), (show EE D F B F by bk), h20⟩
      have h127 : RR D E F := ⟨B, (show BE D E B by bk), (show EE D E B E by bk), (show EE D F B F by bk), h20⟩
      have h132 : RR C E F := ⟨A, (show BE C E A by bk), (show EE C E A E by bk), (show EE C F A F by bk), h20⟩
      have h133 : EA B E F A E F := «lemma:Euclid4» B E F A E F h118 h119
      have h134 : EA B E F C E F := «lemma:Euclid4» B E F C E F h118 h132
      have h139 : ON A J := ⟨F, A, F, h1, (show EE F A F A by bk), (show NE F A by bk)⟩
      have h141 : ON C J := ⟨F, A, F, h1, (show EE F C F A by bk), (show NE F A by bk)⟩
      have h143 : (SS F B A C) ∨ (OS F A C B) := «lemma:twosides» A C F B (by bk) (by bk) h65 h10
      have h365 : E = F := by
        rcases h143 with h249 | h145
        · have h250 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h252 : OS B A C D := ⟨E, h9, (show CO A C E by bk), h10⟩
          have h253 : OS F A C D := «lemma:planeseparation» F B A C D h249 h252
          obtain ⟨M, h254⟩ := id h253
          have h258 : LT F M F D := ⟨M, (show BE F M D by bk), (show EE F M F M by bk)⟩
          have h259 : LT F M F A := «lemma:lessthancongruence» F M F D F A h258 (by bk)
          have h261 : IC M J := ⟨F, F, A, h1, Or.inr (h259)⟩
          have h262 : BE A M C := «lemma:III.02converse» J F F A A C M h1 (by bk) h139 h141 (by bk) (by bk) h261
          have h267 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
          have h270 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h20
          have h274 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
          have h279 : NC D E A := by
            have hf : (CO D E A) → False := by
              intro h276
              have h278 : CO A D C := «lemma:collinear4» E A D C (by bk) (by bk) (by bk)
              exact nc_co_false (show NC A D C by bk) h278
            exact nc_of_not_co hf
          have h286 : CO A C A := Or.inr (Or.inl (show A = A by bk))
          have h288 : NC A E F := «lemma:NChelper» A C F A E h65 h286 (by bk) (by bk)
          have h313 : ¬(BE E M A) := by
            intro h292
            have h295 : RA E A M := «lemma:ray4» E M A (Or.inl h292) (by bk)
            have h296 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
            have h297 : EA F E A F E M := ⟨F, M, F, M, h270, h295, h270, h296, (show EE E F E F by bk), (show EE E M E M by bk), (show EE F M F M by bk), (show NC F E A by bk)⟩
            have h300 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h20
            have h301 : AO F E A F E D := ⟨F, M, D, (show BE F M D by bk), h300, h267, h297⟩
            have h303 : NC D E F := «lemma:rightangleNC» D E F h127
            have h306 : AO F E A D E F := «lemma:angleorderrespectscongruence» F E A F E D D E F h301 (by bk)
            have h307 : AO A E F D E F := «lemma:angleorderrespectscongruence2» F E A D E F A E F h306 (by bk)
            have h310 : EA A E F D E F := «lemma:Euclid4» A E F D E F (by bk) (by bk)
            have h311 : AO A E F A E F := «lemma:angleorderrespectscongruence» A E F D E F A E F h307 h310
            have h312 : ¬(AO A E F A E F) := «lemma:angletrichotomy» A E F A E F h311
            exact h312 h311
          have h317 : CO C A C := Or.inr (Or.inl (show C = C by bk))
          have h320 : NC C E F := «lemma:NChelper» C A F C E (by bk) h317 (by bk) (by bk)
          have h343 : ¬(BE E M C) := by
            intro h322
            have h325 : RA E C M := «lemma:ray4» E M C (Or.inl h322) (by bk)
            have h326 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
            have h327 : EA F E C F E M := ⟨F, M, F, M, h270, h325, h270, h326, (show EE E F E F by bk), (show EE E M E M by bk), (show EE F M F M by bk), (show NC F E C by bk)⟩
            have h329 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h20
            have h330 : AO F E C F E D := ⟨F, M, D, (show BE F M D by bk), h329, h267, h327⟩
            have h332 : NC B E F := «lemma:rightangleNC» B E F h118
            have h334 : NC D E F := «lemma:rightangleNC» D E F (by bk)
            have h337 : AO F E C D E F := «lemma:angleorderrespectscongruence» F E C F E D D E F h330 (by bk)
            have h338 : AO C E F D E F := «lemma:angleorderrespectscongruence2» F E C D E F C E F h337 (by bk)
            have h340 : EA C E F D E F := «lemma:Euclid4» C E F D E F (by bk) (by bk)
            have h341 : AO C E F C E F := «lemma:angleorderrespectscongruence» C E F D E F C E F h338 h340
            have h342 : ¬(AO C E F C E F) := «lemma:angletrichotomy» C E F C E F h341
            exact h342 h341
          have h346 : ¬(BE A M E) := by
            intro h344
            exact h313 (show BE E M A by bk)
          have h347 : CO D M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D M F by bk)))))
          have h351 : NE M E := by
            intro h348
            have h349 : CO D E F := by subst h348; exact h347
            have h350 : NC D E F := «lemma:rightangleNC» D E F h127
            exact nc_co_false h350 h349
          have h358 : ¬(BE A E M) := by
            intro h355
            have h357 : BE E M C := «lemma:3.6a» A E M C h355 (by bk)
            exact h343 h357
          have h360 : M = E := «axiom:connectivity» A M C E (by bk) (by bk) (by bk) h358
          have h363 : E = F := by
            have hf : (NE E F) → False := by
              intro h361
              exact h351 (show M = E by bk)
            exact Classical.byContradiction hf
          exact h363
        · obtain ⟨M, h146⟩ := id h145
          have h150 : LT F M F B := ⟨M, (show BE F M B by bk), (show EE F M F M by bk)⟩
          have h151 : LT F M F A := «lemma:lessthancongruence» F M F B F A h150 (by bk)
          have h153 : IC M J := ⟨F, F, A, h1, Or.inr (h151)⟩
          have h154 : BE A M C := «lemma:III.02converse» J F F A A C M h1 (by bk) h139 h141 (by bk) (by bk) h153
          have h247 : E = F := by
            have hf : (NE E F) → False := by
              intro h155
              have h161 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
              have h164 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h155
              have h167 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
              have h172 : NC B E A := by
                have hf : (CO B E A) → False := by
                  intro h169
                  have h171 : CO A B C := «lemma:collinear4» E A B C (by bk) (by bk) (by bk)
                  exact nc_co_false (show NC A B C by bk) h171
                exact nc_of_not_co hf
              have h179 : CO A C A := Or.inr (Or.inl (show A = A by bk))
              have h180 : NC A E F := «lemma:NChelper» A C F A E h65 h179 (by bk) (by bk)
              have h202 : ¬(BE E M A) := by
                intro h183
                have h186 : RA E A M := «lemma:ray4» E M A (Or.inl h183) (by bk)
                have h187 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
                have h188 : EA F E A F E M := ⟨F, M, F, M, h164, h186, h164, h187, (show EE E F E F by bk), (show EE E M E M by bk), (show EE F M F M by bk), (show NC F E A by bk)⟩
                have h191 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h155
                have h192 : AO F E A F E B := ⟨F, M, B, (show BE F M B by bk), h191, h161, h188⟩
                have h194 : NC B E F := «lemma:rightangleNC» B E F h118
                have h197 : AO F E A B E F := «lemma:angleorderrespectscongruence» F E A F E B B E F h192 (by bk)
                have h198 : AO A E F B E F := «lemma:angleorderrespectscongruence2» F E A B E F A E F h197 (by bk)
                have h200 : AO A E F A E F := «lemma:angleorderrespectscongruence» A E F B E F A E F h198 (by bk)
                have h201 : ¬(AO A E F A E F) := «lemma:angletrichotomy» A E F A E F h200
                exact h201 h200
              have h206 : CO C A C := Or.inr (Or.inl (show C = C by bk))
              have h209 : NC C E F := «lemma:NChelper» C A F C E (by bk) h206 (by bk) (by bk)
              have h229 : ¬(BE E M C) := by
                intro h211
                have h214 : RA E C M := «lemma:ray4» E M C (Or.inl h211) (by bk)
                have h215 : RA E M M := «lemma:ray4» E M M (Or.inr (Or.inl (show M = M by bk))) (by bk)
                have h216 : EA F E C F E M := ⟨F, M, F, M, h164, h214, h164, h215, (show EE E F E F by bk), (show EE E M E M by bk), (show EE F M F M by bk), (show NC F E C by bk)⟩
                have h218 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) h155
                have h219 : AO F E C F E B := ⟨F, M, B, (show BE F M B by bk), h218, h161, h216⟩
                have h221 : NC B E F := «lemma:rightangleNC» B E F h118
                have h224 : AO F E C B E F := «lemma:angleorderrespectscongruence» F E C F E B B E F h219 (by bk)
                have h225 : AO C E F B E F := «lemma:angleorderrespectscongruence2» F E C B E F C E F h224 (by bk)
                have h227 : AO C E F C E F := «lemma:angleorderrespectscongruence» C E F B E F C E F h225 (by bk)
                have h228 : ¬(AO C E F C E F) := «lemma:angletrichotomy» C E F C E F h227
                exact h228 h227
              have h232 : ¬(BE A M E) := by
                intro h230
                exact h202 (show BE E M A by bk)
              have h233 : CO B M F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M F by bk)))))
              have h237 : NE M E := by
                intro h234
                have h235 : CO B E F := by subst h234; exact h233
                have h236 : NC B E F := «lemma:rightangleNC» B E F h118
                exact nc_co_false h236 h235
              have h244 : ¬(BE A E M) := by
                intro h241
                have h243 : BE E M C := «lemma:3.6a» A E M C h241 (by bk)
                exact h229 h243
              have h246 : M = E := «axiom:connectivity» A M C E (by bk) (by bk) (by bk) h244
              exact h237 h246
            exact Classical.byContradiction hf
          exact h247
      exact h20 h365
    exact Classical.byContradiction hf
  exact h366

end Euclid
