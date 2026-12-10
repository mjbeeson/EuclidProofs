import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGflip
import EuclidAuto.L_PGrotate
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angletrichotomy2
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crossbar2
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoffunique
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_triangletoparallelogram
import EuclidAuto.Prop07
import EuclidAuto.Prop23C
import EuclidAuto.Prop31
import EuclidAuto.Prop34
import EuclidAuto.Prop38
import EuclidAuto.Prop41
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:42» (A B C J D K E : 𝕄) (h1 : TR A B C) (h2 : NC J D K) (h3 : MI B E C) :
    ∃ X Z, (PG X E C Z) ∧ (EF A B E C X E C Z) ∧ (EA C E X J D K) ∧ (CO X Z A) := by
  have h4 : (BE B E C) ∧ (EE B E E C) := h3
  have h8 : NC A B C := h1
  have h9 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E C by bk)))))
  have h13 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h15 : NC E C A := «lemma:NChelper» B C A E C (by bk) (by bk) h13 (by bk)
  obtain ⟨f, c, h16⟩ := «proposition:23C» E C J D K A (by bk) h2 h15
  obtain ⟨P, Q, M, h19⟩ := «proposition:31» B E C A (by bk) (by bk)
  have h28 : NC P A E := «lemma:equalanglesNC» A E C P A E (by bk)
  have h35 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h37 : NC B E A := «lemma:NChelper» B C A B E (by bk) h35 (by bk) (by bk)
  have h39 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h42 : NC C E A := «lemma:NChelper» B C A C E (by bk) h39 (by bk) (by bk)
  have h194 : ME E f P Q := by
    have hf : (¬(ME E f P Q)) → False := by
      intro h45
      have h80 : ¬(AO C E f C E A) := by
        intro h46
        have h47 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
        have h48 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
        obtain ⟨m, h49⟩ := «lemma:crossbar2» C E f A C A h46 (by bk) h47 h48
        obtain ⟨F, h59⟩ := «postulate:Euclid5» C M P E A m (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
        have h62 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E m F by bk)))))
        have h64 : CO E f m := «lemma:rayimpliescollinear» E f m (by bk)
        have h68 : CO E f F := «lemma:collinear4» m E f F (by bk) (by bk) (by bk)
        have h69 : CO P A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A F by bk)))))
        have h70 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A Q by bk)))))
        have h75 : CO P F Q := «lemma:collinear4» A P F Q (by bk) (by bk) (by bk)
        have h77 : NE E f := «lemma:ray2» E f m (by bk)
        have h79 : ME E f P Q := ⟨F, h77, (show NE P Q by bk), h68, (show CO P Q F by bk)⟩
        exact h45 h79
      have h84 : SS A f E B := «lemma:samesidecollinear» A f E C B (by bk) (by bk) (by bk)
      obtain ⟨v1_X, v2_U, v3_V, h89'⟩ := (show SS f A E B by bk)
      have h89 : NC E B f := h89'.2.2.2.2.1
      have h91 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B E C by bk)))))
      have h94 : CO E B E := Or.inr (Or.inl (show E = E by bk))
      have h95 : NC E C f := «lemma:NChelper» E B f E C h89 h94 (by bk) (by bk)
      have h152 : ¬(AO C E A C E f) := by
        intro h98
        have h99 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
        have h100 : RA E f f := «lemma:ray4» E f f (Or.inr (Or.inl (show f = f by bk))) (by bk)
        have h101 : SU C E A A B := ⟨h99, (show BE C E B by bk)⟩
        have h102 : SU C E f f B := ⟨h100, (show BE C E B by bk)⟩
        have h103 : AO f E B A E B := «lemma:supplementinequality» C E f f B C E A A B h102 h101 h98
        have h106 : AO B E f A E B := «lemma:angleorderrespectscongruence2» f E B A E B B E f h103 (by bk)
        have h108 : AO B E f B E A := «lemma:angleorderrespectscongruence» B E f A E B B E A h106 (by bk)
        have h109 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
        have h110 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
        obtain ⟨m, h111⟩ := «lemma:crossbar2» B E f A B A h108 (by bk) h109 h110
        have h122 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A Q by bk)))))
        have h124 : CO P A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
        have h127 : NC Q A E := «lemma:NChelper» P A E Q A (by bk) h122 h124 (by bk)
        obtain ⟨F, h129⟩ := «postulate:Euclid5» B M Q E A m (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
        have h132 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E m F by bk)))))
        have h134 : CO E f m := «lemma:rayimpliescollinear» E f m (by bk)
        have h138 : CO E f F := «lemma:collinear4» m E f F (by bk) (by bk) (by bk)
        have h139 : CO Q A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q A F by bk)))))
        have h141 : CO Q A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q A P by bk)))))
        have h146 : CO Q F P := «lemma:collinear4» A Q F P (by bk) (by bk) (by bk)
        have h148 : NE E f := «lemma:ray2» E f m (by bk)
        have h151 : ME E f P Q := ⟨F, h148, (show NE P Q by bk), h138, (show CO P Q F by bk)⟩
        exact h45 h151
      have h157 : EA C E A C E f := by
        have hf : (¬(EA C E A C E f)) → False := by
          intro h153
          have h156 : AO C E A C E f := «lemma:angletrichotomy2» C E A C E f (by bk) (by bk) h153 h80
          exact h152 h156
        exact Classical.byContradiction hf
      obtain ⟨d, a, p, q, h159⟩ := id h157
      have h167 : CO P Q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P A Q by bk))))))
      have h168 : d = p := «lemma:layoffunique» E C d p (by bk) (by bk) (by bk)
      have h169 : EE d a d q := by have hr := (show EE d a p q by bk); subst h168; exact hr
      have h172 : NE E d := «lemma:raystrict» E C d (by bk)
      have h174 : CO E C d := «lemma:rayimpliescollinear» E C d (by bk)
      have h175 : SS A f E d := «lemma:samesidecollinear» A f E C d (by bk) h174 h172
      have h176 : CO E d E := Or.inr (Or.inl (show E = E by bk))
      have h178 : SS A q E d := «lemma:sameside2» A f E d E q h175 (by bk) (by bk)
      have h180 : SS q a E d := «lemma:sameside2» q A E d E a (by bk) (by bk) (by bk)
      have h182 : a = q := «proposition:07» E d a q h172 (by bk) (by bk) (by bk)
      have h183 : CO E A a := «lemma:rayimpliescollinear» E A a (by bk)
      have h184 : CO E f q := «lemma:rayimpliescollinear» E f q (by bk)
      have h185 : CO E A q := by subst h182; exact h183
      have h188 : NE E q := «lemma:raystrict» E f q (by bk)
      have h190 : CO E A f := «lemma:collinear4» q E A f (by bk) (by bk) (by bk)
      have h193 : ME E f P Q := ⟨A, (show NE E f by bk), (show NE P Q by bk), (show CO E f A by bk), h167⟩
      exact h45 h193
    exact Classical.byContradiction hf
  obtain ⟨F, h195⟩ := id h194
  have h200 : PR P Q E C := «lemma:collinearparallel» P Q B C E (by bk) (by bk) (by bk)
  obtain ⟨G, h203⟩ := «lemma:triangletoparallelogram» E C P Q F (by bk) (by bk)
  have h205 : PG G F E C := «lemma:PGflip» F G C E (by bk)
  have h206 : PG F E C G := «lemma:PGrotate» G F E C h205
  have h209 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A Q by bk)))))
  have h211 : PR F E C G := h206.1
  have h212 : NC F E G := («lemma:parallelNC» F E C G h211).2.2.2
  have h214 : CO F G A := «lemma:collinear5» P Q F G A (by bk) (by bk) (by bk) (by bk)
  have h215 : ET F E C A E C := «proposition:41» F E C G A h206 h214
  have h219 : PR P Q E B := «lemma:collinearparallel» P Q C B E (by bk) (by bk) (by bk)
  have h225 : CO B E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h226 : ET A B E A E C := «proposition:38» P Q B E A A E C (by bk) (by bk) (by bk) (by bk) h225 (by bk)
  have h227 : ET A E C A B E := «axiom:ETsymmetric» A B E A E C h226
  have h228 : ET A E C A E B := («axiom:ETpermutation» A E C A B E h227).2.1
  have h229 : ET A E B A E C := «axiom:ETsymmetric» A E C A E B h228
  have h231 : CO A E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h233 : OS B A E C := ⟨E, (show BE B E C by bk), h231, (show NC A E B by bk)⟩
  have h235 : PG E F G C := «lemma:PGflip» F E C G (by bk)
  have h236 : TC F E C C G F := («proposition:34» E F G C h235).2.2.2.2
  have h237 : ET F E C C G F := «axiom:congruentequal» F E C C G F h236
  have h238 : ET F E C F C G := («axiom:ETpermutation» F E C C G F h237).2.2.2.2
  have h239 : ET F C G F E C := «axiom:ETsymmetric» F E C F C G h238
  have h240 : ET F C G F C E := («axiom:ETpermutation» F C G F E C h239).2.1
  have h241 : ET F C E F C G := «axiom:ETsymmetric» F C G F C E h240
  obtain ⟨m, h242⟩ := «lemma:diagonalsmeet» E F G C h235
  have h245 : CO F m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F m C by bk)))))
  have h247 : PR F E C G := (show PG F E C G by bk).1
  have h248 : NC F E C := («lemma:parallelNC» F E C G h247).1
  have h250 : OS E F C G := ⟨m, (show BE E m G by bk), (show CO F C m by bk), (show NC F C E by bk)⟩
  have h254 : ET A E C F E C := «axiom:ETsymmetric» F E C A E C (by bk)
  have h255 : ET A E B F E C := «axiom:ETtransitive» A E B A E C F E C (by bk) h254
  have h256 : ET A E B F C E := («axiom:ETpermutation» A E B F E C h255).2.1
  have h257 : ET A E C F E C := «axiom:ETsymmetric» F E C A E C (by bk)
  have h258 : ET F C G F C E := «axiom:ETsymmetric» F C E F C G (by bk)
  have h259 : ET F C G F E C := («axiom:ETpermutation» F C G F C E h258).2.1
  have h260 : ET F E C F C G := «axiom:ETsymmetric» F C G F E C h259
  have h261 : ET A E C F C G := «axiom:ETtransitive» A E C F E C F C G h257 h260
  have h262 : EF A B E C F E C G := «axiom:paste3» A E B F C E C G E m h256 h261 (by bk) (Or.inr (Or.inr ((show E = E by bk)))) (by bk) (Or.inl (show BE F m C by bk))
  have h264 : NC F E C := («lemma:parallelNC» F E C G h247).1
  have h269 : (E = f) ∨ (E = F) ∨ (f = F) ∨ (BE f E F) ∨ (BE E f F) ∨ (BE E F f) := (show CO E f F by bk)
  have h328 : RA E F f := by
    rcases h269 with h273 | h278 | h283 | h289 | h322 | h325
    · have h276 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h274
          exact (show NE E f by bk) h273
        exact Classical.byContradiction hf
      exact h276
    · have h281 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h279
          exact (show NE E F by bk) h278
        exact Classical.byContradiction hf
      exact h281
    · have h286 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
      have h287 : RA E F f := by subst h283; exact h286
      exact h287
    · have h320 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h290
          have h292 : CO E C E := Or.inr (Or.inl (show E = E by bk))
          have h295 : OS F E C f := ⟨E, (show BE F E f by bk), h292, (show NC E C F by bk)⟩
          have h296 : OS f E C F := «lemma:oppositesidesymmetric» F E C f h295
          have h298 : OS A E C F := «lemma:planeseparation» A f E C F (by bk) h296
          obtain ⟨j, h299⟩ := id h298
          have h302 : CO A j F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A j F by bk)))))
          have h307 : CO Q A F := «lemma:collinear4» P Q A F (by bk) (by bk) (by bk)
          have h311 : CO P A F := «lemma:collinear4» Q P A F (by bk) (by bk) (by bk)
          have h316 : CO P Q j := «lemma:collinear5» A F P Q j (by bk) (by bk) (by bk) (by bk)
          have h317 : ME P Q E C := ⟨j, (show NE P Q by bk), (show NE E C by bk), h316, (show CO E C j by bk)⟩
          obtain ⟨v4_U, v5_V, v6_u, v7_v, v8_X, h319'⟩ := (show PR P Q E C by bk)
          have h319 : ¬(ME P Q E C) := h319'.2.2.2.2.2.2.2.2.1
          exact h319 h317
        exact Classical.byContradiction hf
      exact h320
    · have h323 : RA E F f := «lemma:ray4» E f F (Or.inl h322) (by bk)
      exact h323
    · have h326 : RA E F f := «lemma:ray4» E f F (Or.inr (Or.inr (h325))) (by bk)
      exact h326
  have h329 : EA C E F c E f := «lemma:equalangleshelper» C E F C E F c f (by bk) (by bk) h328
  have h330 : EA F E C f E c := «lemma:equalanglesflip» C E F c E f h329
  have h332 : EA F E C J D K := «lemma:equalanglestransitive» F E C f E c J D K h330 (by bk)
  have h334 : EA C E F J D K := «lemma:equalanglestransitive» C E F F E C J D K (by bk) h332
  exact ⟨F, G, (show (PG F E C G) ∧ (EF A B E C F E C G) ∧ (EA C E F J D K) ∧ (CO F G A) by bk)⟩

end Euclid
