import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_7a
import EuclidAuto.L_3_7b
import EuclidAuto.L_9_5a
import EuclidAuto.L_9_5b
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_twolines2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:planeseparation» (C D A B E : 𝕄) (h1 : SS C D A B) (h2 : OS D A B E) :
    OS C A B E := by
  obtain ⟨Q, G, H, h3⟩ := id h1
  have h11 : NE A B := by
    intro h9
    have h10 : CO A B C := Or.inl h9
    exact nc_co_false (show NC A B C by bk) h10
  obtain ⟨W, h13⟩ := id h2
  have h429 : OS C A B E := by
    have hor : (CO C Q D) ∨ (NC C Q D) := Classical.byCases (fun h : CO C Q D => Or.inl h) (fun h => Or.inr (nc_of_not_co h))
    rcases hor with h19 | h204
    · have h202 : OS C A B E := by
        have hf : (¬(OS C A B E)) → False := by
          intro h20
          have h55 : G = H := by
            have hf : (NE G H) → False := by
              intro h22
              have h25 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G Q by bk)))))
              have h26 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H Q by bk)))))
              have h30 : CO C G D := «lemma:collinear4» Q C G D (by bk) (by bk) (by bk)
              have h35 : NC C A B := by
                have hf : (CO C A B) → False := by
                  intro h33
                  exact nc_co_false (show NC A B C by bk) (show CO A B C by bk)
                exact nc_of_not_co hf
              have h39 : ¬((CO C A B) ∧ (CO D A B)) := by
                intro h37
                exact Or.elim (show (NC C A B) ∨ (NC D A B) by bk) (fun h => nc_co_false h h37.1) (fun h => (fun h => nc_co_false h h37.2) h)
              have h47 : CO D C H := «lemma:collinear4» Q D C H (by bk) (by bk) (by bk)
              have h52 : NE C D := by
                intro h49
                have h51 : OS C A B E := by subst h49; exact h2
                exact h20 h51
              have h54 : G = H := «lemma:twolines2» C D A B G H h52 (by bk) (by bk) (by bk) (by bk) (by bk) h39
              exact h22 h54
            exact Classical.byContradiction hf
          have h58 : BE Q G D := by have hr := (show BE Q H D by bk); subst h55; exact hr
          have h84 : CO E D G := by
            have hf : (NC E D G) → False := by
              intro h59
              have h73 : CO E C G := by
                have hf : (NC E C G) → False := by
                  intro h60
                  have h64 : ¬(BE G C D) := by
                    intro h61
                    have h63 : OS C A B E := «lemma:9.5b» D A B E G C (by bk) h61 h59 (by bk)
                    exact h20 h63
                  have h70 : ¬(BE G D C) := by
                    intro h65
                    have h68 : NC G C E := by
                      have hf : (CO G C E) → False := by
                        intro h66
                        exact nc_co_false h60 (show CO E C G by bk)
                      exact nc_of_not_co hf
                    have h69 : OS C A B E := «lemma:9.5a» D A B E G C h2 h65 h68 (by bk)
                    exact h20 h69
                  have h71 : C = D := «lemma:outerconnectivity» Q G C D (by bk) h58 h64 h70
                  have h72 : OS C A B E := by subst h71; exact h2
                  exact h20 h72
                exact co_of_not_nc hf
              have h74 : CO Q G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h58))))
              have h75 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q G C by bk)))))
              have h77 : CO G D C := «lemma:collinear4» Q G D C h74 h75 (by bk)
              have h82 : CO G D E := «lemma:collinear4» C G D E (by bk) (by bk) (by bk)
              exact nc_co_false h59 (show CO E D G by bk)
            exact co_of_not_nc hf
          have h87 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D W E by bk)))))
          have h91 : CO E W G := «lemma:collinear4» D E W G (by bk) (by bk) (by bk)
          have h95 : CO W G D := «lemma:collinear4» E W G D h91 (by bk) (by bk)
          have h96 : CO B W G := «lemma:collinear4» A B W G (by bk) (by bk) h11
          have h100 : CO A W G := «lemma:collinear4» B A W G (by bk) (by bk) (by bk)
          have h123 : W = G := by
            have hf : (NE W G) → False := by
              intro h102
              have h103 : CO G D B := «lemma:collinear4» W G D B h95 (by bk) h102
              have h110 : G = B := by
                have hf : (NE G B) → False := by
                  intro h106
                  have h107 : CO B D A := «lemma:collinear4» G B D A (by bk) (by bk) h106
                  exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
                exact Classical.byContradiction hf
              have h111 : CO G D A := «lemma:collinear4» W G D A h95 (by bk) h102
              have h118 : G = A := by
                have hf : (NE G A) → False := by
                  intro h114
                  have h115 : CO A D B := «lemma:collinear4» G A D B (by bk) (by bk) h114
                  exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
                exact Classical.byContradiction hf
              have h121 : A = B := «cn:equalitytransitive» A G B (by bk) (by bk)
              exact (show NE A B by bk) h121
            exact Classical.byContradiction hf
          have h125 : BE D G E := by have hr := (show BE D W E by bk); subst h123; exact hr
          have h131 : ¬(BE G D C) := by
            intro h127
            have h128 : BE E G C := «lemma:3.7b» E G D C (by bk) h127
            have h130 : OS C A B E := ⟨G, (show BE C G E by bk), (show CO A B G by bk), (show NC A B C by bk)⟩
            exact h20 h130
          have h136 : ¬(BE G C D) := by
            intro h132
            have h133 : BE E G C := «axiom:innertransitivity» E G D C (by bk) h132
            have h135 : OS C A B E := ⟨G, (show BE C G E by bk), (show CO A B G by bk), (show NC A B C by bk)⟩
            exact h20 h135
          have h157 : ¬(BE C G D) := by
            intro h137
            have h138 : BE D G Q := by have hr := (show BE D H Q by bk); subst h55; exact hr
            have h147 : ¬(BE G D C) := by
              intro h141
              have h144 : BE C G C := «lemma:3.7a» C D G C (by bk) (by bk)
              exact (show NE C C by bk) (show C = C by bk)
            have h152 : ¬(BE G C D) := by
              intro h148
              have h149 : BE C G C := «axiom:innertransitivity» C G D C h137 h148
              exact (show NE C C by bk) (show C = C by bk)
            have h155 : C = D := «lemma:outerconnectivity» Q G C D (by bk) (by bk) h152 h147
            have h156 : OS C A B E := by subst h155; exact h2
            exact h20 h156
          have h159 : CO Q G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q G C by bk)))))
          have h162 : CO C D G := «lemma:collinear4» Q C D G (by bk) (by bk) (by bk)
          have h164 : (G = C) ∨ (G = D) ∨ (C = D) ∨ (BE C G D) ∨ (BE G C D) ∨ (BE G D C) := (show CO G C D by bk)
          have h201 : OS C A B E := by
            rcases h164 with h166 | h173 | h180 | h186 | h191 | h196
            · have h171 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h167
                  have h169 : CO A B C := by have hr := (show CO A B G by bk); subst h166; exact hr
                  exact nc_co_false (show NC A B C by bk) h169
                exact Classical.byContradiction hf
              exact h171
            · have h178 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h174
                  have h176 : CO A B D := by have hr := (show CO A B G by bk); subst h173; exact hr
                  exact nc_co_false (show NC A B D by bk) h176
                exact Classical.byContradiction hf
              exact h178
            · have h184 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h181
                  have h183 : OS C A B E := by subst h180; exact h2
                  exact h20 h183
                exact Classical.byContradiction hf
              exact h184
            · have h189 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h187
                  exact (show ¬(BE C G D) by bk) h186
                exact Classical.byContradiction hf
              exact h189
            · have h194 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h192
                  exact (show ¬(BE G C D) by bk) h191
                exact Classical.byContradiction hf
              exact h194
            · have h199 : OS C A B E := by
                have hf : (¬(OS C A B E)) → False := by
                  intro h197
                  exact (show ¬(BE G D C) by bk) h196
                exact Classical.byContradiction hf
              exact h199
          exact h20 h201
        exact Classical.byContradiction hf
      exact h202
    · have h427 : OS C A B E := by
        have hf : (¬(OS C A B E)) → False := by
          intro h205
          have h208 : NC Q C D := by
            have hf : (CO Q C D) → False := by
              intro h206
              exact nc_co_false h204 (show CO C Q D by bk)
            exact nc_of_not_co hf
          obtain ⟨F, h209⟩ := «postulate:Pasch-inner» C G Q D H (by bk) (by bk) h204
          have h316 : NC E D G := by
            have hf : (CO E D G) → False := by
              intro h214
              have h243 : W = G := by
                have hf : (NE W G) → False := by
                  intro h215
                  have h217 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D W E by bk)))))
                  have h222 : CO D G W := «lemma:collinear4» E D G W (by bk) (by bk) (by bk)
                  have h227 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
                  have h229 : CO G W B := «lemma:collinear5» A B G W B h11 (by bk) (by bk) h227
                  have h230 : CO W D B := «lemma:collinear4» G W D B (by bk) h229 (by bk)
                  have h234 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
                  have h236 : CO G W A := «lemma:collinear5» B A G W A (by bk) (by bk) (by bk) h234
                  have h237 : CO W D A := «lemma:collinear4» G W D A (by bk) h236 (by bk)
                  have h240 : CO D B A := «lemma:collinear4» W D B A h230 h237 (by bk)
                  exact nc_co_false (show NC A B D by bk) (show CO A B D by bk)
                exact Classical.byContradiction hf
              have h245 : BE D G E := by have hr := (show BE D W E by bk); subst h243; exact hr
              have h248 : BE E G F := «axiom:innertransitivity» E G D F (by bk) (by bk)
              have h282 : NC H C E := by
                have hf : (CO H C E) → False := by
                  intro h250
                  have h253 : CO C F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F H by bk)))))
                  have h258 : CO C F E := «lemma:collinear4» H C F E (by bk) (by bk) (by bk)
                  have h262 : BE D F E := «lemma:3.6b» D F G E (by bk) (by bk)
                  have h263 : CO D F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h262))))
                  have h267 : CO F C D := «lemma:collinear4» E F C D (by bk) (by bk) (by bk)
                  have h269 : CO D F G := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F G by bk)))))
                  have h273 : CO D C G := «lemma:collinear4» F D C G (by bk) (by bk) (by bk)
                  have h275 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G Q by bk)))))
                  have h279 : CO C D Q := «lemma:collinear4» G C D Q (by bk) (by bk) (by bk)
                  exact nc_co_false (show NC Q C D by bk) (show CO Q C D by bk)
                exact nc_of_not_co hf
              obtain ⟨M, h283⟩ := «postulate:Pasch-outer» E G F H C h248 (by bk) h282
              have h286 : CO H G M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H G M by bk)))))
              have h289 : CO B H G := «lemma:collinear4» A B H G (by bk) (by bk) h11
              have h292 : CO G M B := «lemma:collinear4» H G M B h286 (by bk) (by bk)
              have h311 : CO A B M := by
                have hor : (B = G) ∨ (NE B G) := Classical.byCases (fun h : B = G => Or.inl h) (fun h => Or.inr h)
                rcases hor with h296 | h306
                · have h299 : CO A H G := «lemma:collinear4» B A H G (by bk) (by bk) (by bk)
                  have h302 : CO G A M := «lemma:collinear4» H G A M (by bk) (by bk) (by bk)
                  have h303 : CO B A M := by subst h296; exact h302
                  exact (show CO A B M by bk)
                · have h308 : CO B M A := «lemma:collinear4» G B M A (by bk) (by bk) (by bk)
                  exact (show CO A B M by bk)
              have h314 : OS C A B E := ⟨M, (show BE C M E by bk), h311, (show NC A B C by bk)⟩
              exact (show ¬(OS C A B E) by bk) h314
            exact nc_of_not_co hf
          have h317 : OS F A B E := «lemma:9.5b» D A B E G F h2 (by bk) h316 (by bk)
          have h333 : NE G H := by
            intro h318
            have h319 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H Q by bk)))))
            have h320 : CO C G Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C G Q by bk)))))
            have h323 : CO Q H C := by have hr := (show CO Q G C by bk); subst h318; exact hr
            have h326 : CO H D C := «lemma:collinear4» Q H D C (by bk) h323 (by bk)
            have h330 : CO D C Q := «lemma:collinear4» H D C Q h326 (by bk) (by bk)
            exact nc_co_false (show NC C Q D by bk) (show CO C Q D by bk)
          have h424 : NC H C E := by
            have hf : (CO H C E) → False := by
              intro h334
              obtain ⟨J, h337⟩ := «postulate:Pasch-inner» E W D G F (by bk) (by bk) h316
              have h340 : CO G J W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G J W by bk)))))
              have h341 : CO E F J := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE E J F by bk))))))
              have h343 : CO C F H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F H by bk)))))
              have h347 : CO H F E := «lemma:collinear4» C H F E (by bk) (by bk) (by bk)
              have h358 : CO G H W := «lemma:collinear5» A B G H W h11 (by bk) (by bk) (by bk)
              have h365 : NE G W := by
                intro h360
                have h361 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D W E by bk)))))
                have h362 : CO D G E := by subst h360; exact h361
                exact nc_co_false (show NC E D G by bk) (show CO E D G by bk)
              have h366 : CO E J H := «lemma:collinear4» F E J H (by bk) (by bk) (by bk)
              have h367 : CO W J H := «lemma:collinear4» G W J H (by bk) (by bk) h365
              have h403 : NE H W := by
                intro h370
                have h371 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D W E by bk)))))
                have h372 : CO D H E := by subst h370; exact h371
                have h373 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H Q by bk)))))
                have h375 : CO H E Q := «lemma:collinear4» D H E Q h372 h373 (by bk)
                have h378 : NE H E := by have hr := (show NE W E by bk); subst h370; exact hr
                have h379 : CO E Q C := «lemma:collinear4» H E Q C h375 (by bk) h378
                have h389 : E = C := by
                  have hf : (NE E C) → False := by
                    intro h382
                    have h383 : CO C Q H := «lemma:collinear4» E C Q H (by bk) (by bk) h382
                    have h387 : CO Q C D := «lemma:collinear4» H Q C D (by bk) (by bk) (by bk)
                    exact nc_co_false (show NC Q C D by bk) h387
                  exact Classical.byContradiction hf
                have h391 : CO C W D := by have hr := (show CO E W D by bk); subst h389; exact hr
                have h392 : CO C H D := by subst h370; exact h391
                have h394 : CO D H Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D H Q by bk)))))
                have h396 : CO H C Q := «lemma:collinear4» D H C Q (by bk) h394 (by bk)
                have h400 : CO Q C D := «lemma:collinear4» H Q C D (by bk) (by bk) (by bk)
                exact nc_co_false (show NC C Q D by bk) (show CO C Q D by bk)
              have h415 : J = H := by
                have hf : (NE J H) → False := by
                  intro h404
                  have h405 : CO H E W := «lemma:collinear4» J H E W (by bk) (by bk) h404
                  have h408 : CO W E G := «lemma:collinear4» H W E G (by bk) (by bk) h403
                  have h409 : CO D W E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D W E by bk)))))
                  have h412 : CO E G D := «lemma:collinear4» W E G D h408 (by bk) (by bk)
                  exact nc_co_false (show NC E D G by bk) (show CO E D G by bk)
                exact Classical.byContradiction hf
              have h417 : BE E H F := by have hr := (show BE E J F by bk); subst h415; exact hr
              have h420 : BE C H E := «lemma:3.7a» C F H E (by bk) (by bk)
              have h422 : OS C A B E := ⟨H, h420, (show CO A B H by bk), (show NC A B C by bk)⟩
              exact (show ¬(OS C A B E) by bk) h422
            exact nc_of_not_co hf
          have h425 : OS C A B E := «lemma:9.5a» F A B E H C h317 (by bk) h424 (by bk)
          exact (show ¬(OS C A B E) by bk) h425
        exact Classical.byContradiction hf
      exact h427
  exact h429

end Euclid
