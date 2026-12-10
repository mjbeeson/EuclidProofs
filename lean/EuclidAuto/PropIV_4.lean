import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_RTcongruence
import EuclidAuto.L_RTsymmetric
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_angleordertransitive
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_fivehelper
import EuclidAuto.L_footbetween
import EuclidAuto.L_footonray
import EuclidAuto.L_halfangleisacute
import EuclidAuto.L_hypotenuseleg
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_supplementinequality
import EuclidAuto.L_supplements2
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop08
import EuclidAuto.Prop09
import EuclidAuto.Prop12
import EuclidAuto.Prop13
import EuclidAuto.Prop26B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.4» (A B C : 𝕄) (h1 : NC A B C) :
    ∃ J D E F G, (CI J D D E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C A J G) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G A) := by
  have h2 : NE A B := («lemma:NCdistinct» A B C h1).1
  obtain ⟨p, h8⟩ := «proposition:09» A B C h1
  obtain ⟨x, y, h11⟩ := (show IA A B C p by bk)
  have h15 : CO B A x := «lemma:rayimpliescollinear» B A x (by bk)
  have h16 : NE B x := «lemma:raystrict» B A x (by bk)
  have h18 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h20 : NC B x C := «lemma:NChelper» B A C B x (by bk) h18 h15 h16
  have h22 : CO B C y := «lemma:rayimpliescollinear» B C y (by bk)
  have h23 : NE B y := «lemma:raystrict» B C y (by bk)
  have h24 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h25 : NC B y x := «lemma:NChelper» B C x B y (by bk) h24 h22 h23
  have h27 : TR x B y := (show NC x B y by bk)
  have h28 : RA B x A := «lemma:ray5» B A x (by bk)
  have h29 : RA B y C := «lemma:ray5» B C y (by bk)
  obtain ⟨b, h30⟩ := «lemma:crossbar» x B y p A C h27 (by bk) h28 h29
  have h34 : NC A B p := «lemma:equalanglesNC» p B C A B p (by bk)
  have h39 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h40 : EA A B p A B b := «lemma:equalangleshelper» A B p A B p A b (by bk) h39 (by bk)
  have h42 : EA A B b p B C := «lemma:equalanglestransitive» A B b A B p p B C (by bk) (by bk)
  have h43 : NC p B C := «lemma:equalanglesNC» A B b p B C h42
  have h47 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h48 : EA p B C b B C := «lemma:equalangleshelper» p B C p B C b C (by bk) (by bk) h47
  have h49 : EA A B b b B C := «lemma:equalanglestransitive» A B b p B C b B C h42 h48
  obtain ⟨q, h51⟩ := «proposition:09» B C A (by bk)
  obtain ⟨s, t, h54⟩ := (show IA B C A q by bk)
  have h58 : CO C B s := «lemma:rayimpliescollinear» C B s (by bk)
  have h59 : NE C s := «lemma:raystrict» C B s (by bk)
  have h60 : CO C B C := Or.inr (Or.inl (show C = C by bk))
  have h62 : NC C s A := «lemma:NChelper» C B A C s (by bk) h60 h58 h59
  have h64 : CO C A t := «lemma:rayimpliescollinear» C A t (by bk)
  have h65 : NE C t := «lemma:raystrict» C A t (by bk)
  have h66 : CO C A C := Or.inr (Or.inl (show C = C by bk))
  have h67 : NC C t s := «lemma:NChelper» C A s C t (by bk) h66 h64 h65
  have h69 : TR s C t := (show NC s C t by bk)
  have h70 : RA C s B := «lemma:ray5» C B s (by bk)
  have h73 : RA C A b := «lemma:ray4» C b A (Or.inl (show BE C b A by bk)) (by bk)
  have h74 : RA C t b := «lemma:ray3» C A t b (by bk) h73
  obtain ⟨D, h75⟩ := «lemma:crossbar» s C t q B b h69 (by bk) h70 h74
  have h80 : RA B b D := «lemma:ray4» B D b (Or.inl (show BE B D b by bk)) (by bk)
  have h81 : NC A B b := «lemma:equalanglesNC» A B p A B b h40
  have h83 : EA A B b A B D := «lemma:equalangleshelper» A B b A B b A D (by bk) h39 h80
  have h85 : EA A B D b B C := «lemma:equalanglestransitive» A B D A B b b B C (by bk) h49
  have h86 : NC b B C := «lemma:equalanglesNC» A B D b B C h85
  have h88 : EA b B C D B C := «lemma:equalangleshelper» b B C b B C D C (by bk) h80 h47
  have h89 : EA A B D D B C := «lemma:equalanglestransitive» A B D b B C D B C h85 h88
  have h91 : NC B C q := «lemma:equalanglesNC» q C A B C q (by bk)
  have h95 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h96 : EA B C q B C D := «lemma:equalangleshelper» B C q B C q B D (by bk) h95 (by bk)
  have h98 : EA B C D q C A := «lemma:equalanglestransitive» B C D B C q q C A (by bk) (by bk)
  have h99 : NC q C A := «lemma:equalanglesNC» B C D q C A h98
  have h102 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h103 : EA q C A D C A := «lemma:equalangleshelper» q C A q C A D A (by bk) (by bk) h102
  have h104 : EA B C D D C A := «lemma:equalanglestransitive» B C D q C A D C A h98 h103
  have h106 : NC A B D := «lemma:equalanglesNC» D B C A B D (by bk)
  have h108 : NC B C D := «lemma:equalanglesNC» D C A B C D (by bk)
  have h109 : NC D B C := «lemma:equalanglesNC» A B D D B C h89
  have h110 : NC D C A := «lemma:equalanglesNC» B C D D C A h104
  have h112 : NC b B C := «lemma:equalanglesNC» b B C b B C (by bk)
  have h114 : AS A B b b B C A B C := ⟨b, (show EA A B b A B b by bk), (show EA b B C b B C by bk), (show BE A b C by bk)⟩
  have h116 : AS b B C b B C A B C := «lemma:anglesumrespectscongruence» A B b b B C A B C b B C b B C h114 h49 (by bk)
  have h117 : AC b B C := «lemma:halfangleisacute» b B C b B C A B C h116 (by bk)
  obtain ⟨f, g, h, h119⟩ := id h117
  have h122 : AO D B C f g h := «lemma:angleorderrespectscongruence2» b B C f g h D B C (by bk) (by bk)
  have h123 : AC D B C := ⟨f, g, h, (show RR f g h by bk), h122⟩
  have h126 : EA D B A b B C := «lemma:equalanglestransitive» D B A A B D b B C (by bk) h85
  obtain ⟨i, j, k, h127⟩ := id h117
  have h130 : AO D B A i j k := «lemma:angleorderrespectscongruence2» b B C i j k D B A (by bk) h126
  have h131 : AC D B A := ⟨i, j, k, (show RR i j k by bk), h130⟩
  have h133 : NC C s q := «lemma:NChelper» C B q C s (by bk) h60 h58 h59
  have h137 : NC C t q := «lemma:NChelper» C A q C t (by bk) h66 h64 h65
  have h140 : AS s C q q C t s C t := ⟨q, (show EA s C q s C q by bk), (show EA q C t q C t by bk), (show BE s q t by bk)⟩
  have h143 : RA C q q := «lemma:ray4» C q q (Or.inr (Or.inl (show q = q by bk))) (by bk)
  have h144 : EA B C q s C q := «lemma:equalangleshelper» B C q B C q s q (by bk) (by bk) h143
  have h146 : EA s C q q C A := «lemma:equalanglestransitive» s C q B C q q C A (by bk) (by bk)
  have h147 : EA q C A q C t := «lemma:equalangleshelper» q C A q C A q t (by bk) h143 (by bk)
  have h148 : EA s C q q C t := «lemma:equalanglestransitive» s C q q C A q C t h146 h147
  have h150 : AS q C t q C t s C t := «lemma:anglesumrespectscongruence» s C q q C t s C t q C t q C t h140 h148 (by bk)
  have h151 : AC q C t := «lemma:halfangleisacute» q C t q C t s C t h150 (by bk)
  have h153 : EA D C A q C t := «lemma:equalanglestransitive» D C A q C A q C t (by bk) h147
  obtain ⟨l, m, n, h154⟩ := id h151
  have h157 : AO D C A l m n := «lemma:angleorderrespectscongruence2» q C t l m n D C A (by bk) h153
  have h158 : AC D C A := ⟨l, m, n, (show RR l m n by bk), h157⟩
  have h161 : EA D C B D C A := «lemma:equalanglestransitive» D C B B C D D C A (by bk) h104
  have h162 : EA D C B q C t := «lemma:equalanglestransitive» D C B D C A q C t h161 h153
  obtain ⟨d, e, z, h163⟩ := id h151
  have h166 : AO D C B d e z := «lemma:angleorderrespectscongruence2» q C t d e z D C B (by bk) h162
  have h167 : AC D C B := ⟨d, e, z, (show RR d e z by bk), h166⟩
  obtain ⟨F, h168⟩ := «proposition:12» B C D (by bk) h108
  have h169 : BE B F C := «lemma:footbetween» D F B C h168 h123 h167
  obtain ⟨E, h171⟩ := «proposition:12» B A D (by bk) (by bk)
  have h172 : RA B A E := «lemma:footonray» D E B A h171 h131
  obtain ⟨G, h174⟩ := «proposition:12» C A D (by bk) (by bk)
  have h175 : RA C A G := «lemma:footonray» D G C A h174 h158
  obtain ⟨u, h176⟩ := id h171
  have h180 : NE B E := «lemma:raystrict» B A E h172
  have h181 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h182 : CO u E B := «lemma:collinear5» B A u E B (by bk) (by bk) (by bk) h181
  have h183 : RR B E D := «lemma:collinearright» u E D B (by bk) h182 h180
  have h184 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h185 : CO u E A := «lemma:collinear5» B A u E A (by bk) (by bk) (by bk) h184
  obtain ⟨v, h186⟩ := id h168
  have h192 : CO v F B := «lemma:collinear5» B C v F B (by bk) (by bk) (by bk) h24
  have h193 : RR B F D := «lemma:collinearright» v F D B (by bk) h192 (by bk)
  have h194 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h197 : CO v F C := «lemma:collinear5» B C v F C (by bk) (by bk) (by bk) h194
  have h198 : RR C F D := «lemma:collinearright» v F D C (by bk) h197 (by bk)
  obtain ⟨w, h199⟩ := id h174
  have h203 : NE C G := «lemma:raystrict» C A G h175
  have h204 : CO C A C := Or.inr (Or.inl (show C = C by bk))
  have h205 : CO w G C := «lemma:collinear5» C A w G C (by bk) (by bk) (by bk) h204
  have h206 : RR C G D := «lemma:collinearright» w G D C (by bk) h205 h203
  have h207 : CO C A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h208 : CO w G A := «lemma:collinear5» C A w G A (by bk) (by bk) (by bk) h207
  have h212 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h214 : EA D B A D B E := «lemma:equalangleshelper» D B A D B A D E (by bk) h212 h172
  have h216 : EA D B E A B D := «lemma:equalanglestransitive» D B E D B A A B D (by bk) (by bk)
  have h217 : EA D B E D B C := «lemma:equalanglestransitive» D B E A B D D B C h216 h89
  have h219 : RA B C F := «lemma:ray4» B F C (Or.inl h169) (by bk)
  have h221 : EA D B C D B F := «lemma:equalangleshelper» D B C D B C D F (by bk) h212 h219
  have h222 : EA D B E D B F := «lemma:equalanglestransitive» D B E D B C D B F h217 h221
  have h223 : EA B E D B F D := «lemma:Euclid4» B E D B F D h183 h193
  have h224 : NC B E D := «lemma:rightangleNC» B E D h183
  have h226 : TR D B E := (show NC D B E by bk)
  have h227 : NC B F D := «lemma:rightangleNC» B F D h193
  have h229 : TR D B F := (show NC D B F by bk)
  have h231 : (EE B E B F) ∧ (EE D E D F) ∧ (EA B D E B D F) := «proposition:26B» D B E D B F h226 h229 h222 h223 (by bk)
  have h235 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h238 : RA C B F := «lemma:ray4» C F B (Or.inl (show BE C F B by bk)) (by bk)
  have h240 : EA D C B D C F := «lemma:equalangleshelper» D C B D C B D F (by bk) h235 h238
  have h242 : EA D C F D C A := «lemma:equalanglestransitive» D C F D C B D C A (by bk) h161
  have h244 : EA D C A D C G := «lemma:equalangleshelper» D C A D C A D G (by bk) h235 h175
  have h245 : EA D C F D C G := «lemma:equalanglestransitive» D C F D C A D C G h242 h244
  have h246 : EA C F D C G D := «lemma:Euclid4» C F D C G D h198 h206
  have h247 : NC C F D := «lemma:rightangleNC» C F D h198
  have h249 : TR D C F := (show NC D C F by bk)
  have h250 : NC C G D := «lemma:rightangleNC» C G D h206
  have h252 : TR D C G := (show NC D C G by bk)
  have h254 : (EE C F C G) ∧ (EE D F D G) ∧ (EA C D F C D G) := «proposition:26B» D C F D C G h249 h252 h245 h246 (by bk)
  have h256 : EE D E D G := «lemma:congruencetransitive» D E D F D G (by bk) (by bk)
  obtain ⟨J, h260⟩ := «postulate:Euclid3» D E (by bk)
  have h262 : ON E J := ⟨D, E, D, h260, (show EE D E D E by bk), (show NE D E by bk)⟩
  have h264 : ON F J := ⟨D, E, D, h260, (show EE D F D E by bk), (show NE D E by bk)⟩
  have h265 : ON G J := ⟨D, E, D, h260, (show EE D G D E by bk), (show NE D E by bk)⟩
  have h268 : CO A b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A b C by bk)))))
  have h272 : NC b A D := «lemma:NChelper» C A D b A (by bk) (by bk) h207 (by bk)
  have h275 : AS B A D D A b B A b := ⟨D, (show EA B A D B A D by bk), (show EA D A b D A b by bk), (show BE B D b by bk)⟩
  have h277 : RA A C b := «lemma:ray4» A b C (Or.inl (show BE A b C by bk)) (by bk)
  have h278 : RA A b C := «lemma:ray5» A C b h277
  have h280 : NC b A B := «lemma:NChelper» C A B b A (by bk) (by bk) h207 (by bk)
  have h284 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h2
  have h285 : EA B A b B A C := «lemma:equalangleshelper» B A b B A b B C (by bk) h284 h278
  have h286 : NE A D := («lemma:NCdistinct» b A D h272).2.1
  have h288 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) h286
  have h289 : EA D A b D A C := «lemma:equalangleshelper» D A b D A b D C (by bk) h288 h278
  have h290 : AS B A D D A C B A b := «lemma:anglesumrespectscongruence» B A D D A b B A b B A D D A C h275 (by bk) h289
  have h291 : AS B A D D A C B A C := «lemma:anglesumcongruence» B A D D A C B A b B A C h290 h285
  have h293 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
  have h464 : BE B E A := by
    rcases h293 with h295 | h297 | h351
    · exact h295
    · have h299 : RR B A D := by subst h297; exact h183
      have h300 : EE D A D G := by subst h297; exact h256
      have h301 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
      have h349 : BE B E A := by
        rcases h301 with h303 | h315 | h338
        · have h313 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h304
              have h307 : RR A G D := «lemma:collinearright» w G D A (by bk) h208 (by bk)
              have h308 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h307
              have h311 : LT G D G D := «lemma:lessthancongruence» G D A D G D (by bk) (by bk)
              have h312 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h311
              exact h312 h311
            exact Classical.byContradiction hf
          exact h313
        · have h336 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h316
              have h318 : RR C A D := by subst h315; exact h206
              obtain ⟨a, h319⟩ := «lemma:extension» B A B A (by bk) (by bk)
              have h321 : CO B A a := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A a by bk)))))
              have h324 : RR a A D := «lemma:collinearright» B A D a h299 h321 (by bk)
              have h325 : NC a A D := «lemma:rightangleNC» a A D h324
              have h327 : RT a A D D A B := «proposition:13» B A a D (by bk) (by bk)
              have h328 : RR D A C := «lemma:8.2» C A D h318
              have h329 : EA a A D D A C := «lemma:Euclid4» a A D D A C h324 h328
              have h330 : RT D A C D A B := «lemma:RTcongruence» a A D D A B D A C h327 h329
              have h331 : RT D A B D A C := «lemma:RTsymmetric» D A C D A B h330
              have h333 : RT B A D D A C := «lemma:RTcongruence» D A B D A C B A D h331 (by bk)
              have h334 : AO D A C D A C := «lemma:fivehelper» B A D D A C B A C D A C h291 h333
              have h335 : ¬(AO D A C D A C) := «lemma:angletrichotomy» D A C D A C h334
              exact h335 h334
            exact Classical.byContradiction hf
          exact h336
        · have h347 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h339
              have h341 : RR A G D := «lemma:collinearright» w G D A (by bk) h208 (by bk)
              have h342 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h341
              have h345 : LT G D G D := «lemma:lessthancongruence» G D A D G D (by bk) (by bk)
              have h346 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h345
              exact h346 h345
            exact Classical.byContradiction hf
          exact h347
      exact h349
    · have h353 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
      have h354 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h353
      have h356 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
      have h462 : BE B E A := by
        rcases h356 with h358 | h396 | h406
        · have h394 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h359
              have h362 : RR A G D := «lemma:collinearright» w G D A (by bk) h208 (by bk)
              have h363 : RR D E A := «lemma:8.2» A E D h353
              have h364 : RR D G A := «lemma:8.2» A G D h362
              have h366 : EE E A G A := «lemma:hypotenuseleg» D E A D G A h363 h364 (by bk) h256
              have h368 : NC A E D := «lemma:rightangleNC» A E D h353
              have h369 : TR A E D := h368
              have h370 : NC A G D := «lemma:rightangleNC» A G D h362
              have h371 : TR A G D := h370
              have h374 : EA E A D G A D := («proposition:08» A E D A G D h369 h371 (by bk) (by bk) (by bk)).1
              have h376 : RT E A D D A B := «proposition:13» B A E D h351 (by bk)
              have h379 : RA A C G := «lemma:ray4» A G C (Or.inl (show BE A G C by bk)) (by bk)
              have h381 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) h286
              have h382 : EA D A C D A G := «lemma:equalangleshelper» D A C D A C D G (by bk) h381 h379
              have h385 : EA E A D D A G := «lemma:equalanglestransitive» E A D G A D D A G h374 (by bk)
              have h387 : EA E A D D A C := «lemma:equalanglestransitive» E A D D A G D A C h385 (by bk)
              have h388 : RT D A C D A B := «lemma:RTcongruence» E A D D A B D A C h376 h387
              have h389 : RT D A B D A C := «lemma:RTsymmetric» D A C D A B h388
              have h391 : RT B A D D A C := «lemma:RTcongruence» D A B D A C B A D h389 (by bk)
              have h392 : AO D A C D A C := «lemma:fivehelper» B A D D A C B A C D A C h291 h391
              have h393 : ¬(AO D A C D A C) := «lemma:angletrichotomy» D A C D A C h392
              exact h393 h392
            exact Classical.byContradiction hf
          exact h394
        · have h404 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h397
              have h399 : EE D E D A := by subst h396; exact h256
              have h402 : LT E D E D := «lemma:lessthancongruence» E D A D E D (by bk) (by bk)
              have h403 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h402
              exact h403 h402
            exact Classical.byContradiction hf
          exact h404
        · have h460 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h407
              have h409 : RR A G D := «lemma:collinearright» w G D A (by bk) h208 (by bk)
              have h410 : RR D E A := «lemma:8.2» A E D h353
              have h411 : RR D G A := «lemma:8.2» A G D h409
              have h413 : EE E A G A := «lemma:hypotenuseleg» D E A D G A h410 h411 (by bk) h256
              have h415 : NC A E D := «lemma:rightangleNC» A E D h353
              have h416 : TR A E D := h415
              have h417 : NC A G D := «lemma:rightangleNC» A G D h409
              have h418 : TR A G D := h417
              have h421 : EA E A D G A D := («proposition:08» A E D A G D h416 h418 (by bk) (by bk) (by bk)).1
              have h423 : RT E A D D A B := «proposition:13» B A E D h351 (by bk)
              have h425 : RT G A D D A C := «proposition:13» C A G D h406 (by bk)
              have h426 : EA D A B D A C := («lemma:supplements2» E A D D A B G A D D A C h423 h421 h425).1
              have h427 : RT D A B E A D := «lemma:RTsymmetric» E A D D A B h423
              have h429 : RT B A D E A D := «lemma:RTcongruence» D A B E A D B A D h427 (by bk)
              have h430 : AO D A C E A D := «lemma:fivehelper» B A D D A C B A C E A D h291 h429
              have h431 : AO D A B E A D := «lemma:angleorderrespectscongruence2» D A C E A D D A B h430 h426
              have h432 : (AC E A D) ∧ (AC E D A) ∧ (AC D A E) ∧ (AC A D E) := «lemma:anglesofrightareacute» A E D h353
              obtain ⟨H, I, K, h434⟩ := (show AC E A D by bk)
              have h437 : NC H I K := «lemma:rightangleNC» H I K (by bk)
              have h438 : NE H I := («lemma:NCdistinct» H I K h437).1
              obtain ⟨L, h439⟩ := «lemma:extension» H I H I h438 h438
              have h441 : NE I K := («lemma:NCdistinct» H I K h437).2.1
              have h444 : RA I K K := «lemma:ray4» I K K (Or.inr (Or.inl (show K = K by bk))) h441
              have h445 : SU H I K K L := ⟨h444, (show BE H I L by bk)⟩
              have h447 : SU E A D D B := ⟨h288, (show BE E A B by bk)⟩
              have h448 : AO K I L D A B := «lemma:supplementinequality» H I K K L E A D D B h445 h447 (by bk)
              have h449 : AO K I L E A D := «lemma:angleordertransitive» K I L D A B E A D h448 h431
              have h450 : AO K I L H I K := «lemma:angleordertransitive» K I L E A D H I K h449 (by bk)
              have h451 : CO H I L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H I L by bk)))))
              have h454 : RR L I K := «lemma:collinearright» H I K L (by bk) h451 (by bk)
              have h455 : RR K I L := «lemma:8.2» L I K h454
              have h456 : EA H I K K I L := «lemma:Euclid4» H I K K I L (by bk) h455
              have h458 : AO K I L K I L := «lemma:angleorderrespectscongruence» K I L H I K K I L h450 (by bk)
              have h459 : ¬(AO K I L K I L) := «lemma:angletrichotomy» K I L K I L h458
              exact h459 h458
            exact Classical.byContradiction hf
          exact h460
      exact h462
  have h465 : AS D A C B A D B A C := («lemma:anglesumcommutative» B A D D A C B A C h291).2
  have h467 : AS D A C B A D C A B := «lemma:anglesumcongruence» D A C B A D B A C C A B h465 (by bk)
  have h470 : AS C A D D A B C A B := «lemma:anglesumrespectscongruence» D A C B A D C A B C A D D A B h467 (by bk) (by bk)
  have h471 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
  have h642 : BE C G A := by
    rcases h471 with h473 | h475 | h529
    · exact h473
    · have h477 : RR C A D := by subst h475; exact h206
      have h478 : EE D A D E := by have hr := (show EE D G D E by bk); subst h475; exact hr
      have h479 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
      have h527 : BE C G A := by
        rcases h293 with h481 | h493 | h516
        · have h491 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h482
              have h485 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
              have h486 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h485
              have h489 : LT E D E D := «lemma:lessthancongruence» E D A D E D (by bk) (by bk)
              have h490 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h489
              exact h490 h489
            exact Classical.byContradiction hf
          exact h491
        · have h514 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h494
              have h496 : RR B A D := by subst h493; exact h183
              obtain ⟨c, h497⟩ := «lemma:extension» C A C A (by bk) (by bk)
              have h499 : CO C A c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C A c by bk)))))
              have h502 : RR c A D := «lemma:collinearright» C A D c h477 h499 (by bk)
              have h503 : NC c A D := «lemma:rightangleNC» c A D h502
              have h505 : RT c A D D A C := «proposition:13» C A c D (by bk) (by bk)
              have h506 : RR D A B := «lemma:8.2» B A D h496
              have h507 : EA c A D D A B := «lemma:Euclid4» c A D D A B h502 h506
              have h508 : RT D A B D A C := «lemma:RTcongruence» c A D D A C D A B h505 h507
              have h509 : RT D A C D A B := «lemma:RTsymmetric» D A B D A C h508
              have h511 : RT C A D D A B := «lemma:RTcongruence» D A C D A B C A D h509 (by bk)
              have h512 : AO D A B D A B := «lemma:fivehelper» C A D D A B C A B D A B h470 h511
              have h513 : ¬(AO D A B D A B) := «lemma:angletrichotomy» D A B D A B h512
              exact h513 h512
            exact Classical.byContradiction hf
          exact h514
        · have h525 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h517
              have h519 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
              have h520 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h519
              have h523 : LT E D E D := «lemma:lessthancongruence» E D A D E D (by bk) (by bk)
              have h524 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h523
              exact h524 h523
            exact Classical.byContradiction hf
          exact h525
      exact h527
    · have h531 : RR A G D := «lemma:collinearright» w G D A (by bk) h208 (by bk)
      have h532 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h531
      have h534 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
      have h640 : BE C G A := by
        rcases h293 with h536 | h574 | h584
        · have h572 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h537
              have h540 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
              have h541 : RR D G A := «lemma:8.2» A G D h531
              have h542 : RR D E A := «lemma:8.2» A E D h540
              have h544 : EE G A E A := «lemma:hypotenuseleg» D G A D E A h541 h542 (by bk) (by bk)
              have h546 : NC A G D := «lemma:rightangleNC» A G D h531
              have h547 : TR A G D := h546
              have h548 : NC A E D := «lemma:rightangleNC» A E D h540
              have h549 : TR A E D := h548
              have h552 : EA G A D E A D := («proposition:08» A G D A E D h547 h549 (by bk) (by bk) (by bk)).1
              have h554 : RT G A D D A C := «proposition:13» C A G D h529 (by bk)
              have h557 : RA A B E := «lemma:ray4» A E B (Or.inl (show BE A E B by bk)) h2
              have h559 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) h286
              have h560 : EA D A B D A E := «lemma:equalangleshelper» D A B D A B D E (by bk) h559 h557
              have h563 : EA G A D D A E := «lemma:equalanglestransitive» G A D E A D D A E h552 (by bk)
              have h565 : EA G A D D A B := «lemma:equalanglestransitive» G A D D A E D A B h563 (by bk)
              have h566 : RT D A B D A C := «lemma:RTcongruence» G A D D A C D A B h554 h565
              have h567 : RT D A C D A B := «lemma:RTsymmetric» D A B D A C h566
              have h569 : RT C A D D A B := «lemma:RTcongruence» D A C D A B C A D h567 (by bk)
              have h570 : AO D A B D A B := «lemma:fivehelper» C A D D A B C A B D A B h470 h569
              have h571 : ¬(AO D A B D A B) := «lemma:angletrichotomy» D A B D A B h570
              exact h571 h570
            exact Classical.byContradiction hf
          exact h572
        · have h582 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h575
              have h577 : EE D G D A := by have hr := (show EE D G D E by bk); subst h574; exact hr
              have h580 : LT G D G D := «lemma:lessthancongruence» G D A D G D (by bk) (by bk)
              have h581 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h580
              exact h581 h580
            exact Classical.byContradiction hf
          exact h582
        · have h638 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h585
              have h587 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
              have h588 : RR D G A := «lemma:8.2» A G D h531
              have h589 : RR D E A := «lemma:8.2» A E D h587
              have h591 : EE G A E A := «lemma:hypotenuseleg» D G A D E A h588 h589 (by bk) (by bk)
              have h593 : NC A G D := «lemma:rightangleNC» A G D h531
              have h594 : TR A G D := h593
              have h595 : NC A E D := «lemma:rightangleNC» A E D h587
              have h596 : TR A E D := h595
              have h599 : EA G A D E A D := («proposition:08» A G D A E D h594 h596 (by bk) (by bk) (by bk)).1
              have h601 : RT G A D D A C := «proposition:13» C A G D h529 (by bk)
              have h603 : RT E A D D A B := «proposition:13» B A E D h584 (by bk)
              have h604 : EA D A C D A B := («lemma:supplements2» G A D D A C E A D D A B h601 h599 h603).1
              have h605 : RT D A C G A D := «lemma:RTsymmetric» G A D D A C h601
              have h607 : RT C A D G A D := «lemma:RTcongruence» D A C G A D C A D h605 (by bk)
              have h608 : AO D A B G A D := «lemma:fivehelper» C A D D A B C A B G A D h470 h607
              have h609 : AO D A C G A D := «lemma:angleorderrespectscongruence2» D A B G A D D A C h608 h604
              have h610 : (AC G A D) ∧ (AC G D A) ∧ (AC D A G) ∧ (AC A D G) := «lemma:anglesofrightareacute» A G D h531
              obtain ⟨M, N, O, h612⟩ := (show AC G A D by bk)
              have h615 : NC M N O := «lemma:rightangleNC» M N O (by bk)
              have h616 : NE M N := («lemma:NCdistinct» M N O h615).1
              obtain ⟨P, h617⟩ := «lemma:extension» M N M N h616 h616
              have h619 : NE N O := («lemma:NCdistinct» M N O h615).2.1
              have h622 : RA N O O := «lemma:ray4» N O O (Or.inr (Or.inl (show O = O by bk))) h619
              have h623 : SU M N O O P := ⟨h622, (show BE M N P by bk)⟩
              have h625 : SU G A D D C := ⟨h288, (show BE G A C by bk)⟩
              have h626 : AO O N P D A C := «lemma:supplementinequality» M N O O P G A D D C h623 h625 (by bk)
              have h627 : AO O N P G A D := «lemma:angleordertransitive» O N P D A C G A D h626 h609
              have h628 : AO O N P M N O := «lemma:angleordertransitive» O N P G A D M N O h627 (by bk)
              have h629 : CO M N P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M N P by bk)))))
              have h632 : RR P N O := «lemma:collinearright» M N O P (by bk) h629 (by bk)
              have h633 : RR O N P := «lemma:8.2» P N O h632
              have h634 : EA M N O O N P := «lemma:Euclid4» M N O O N P (by bk) h633
              have h636 : AO O N P O N P := «lemma:angleorderrespectscongruence» O N P M N O O N P h628 (by bk)
              have h637 : ¬(AO O N P O N P) := «lemma:angletrichotomy» O N P O N P h636
              exact h637 h636
            exact Classical.byContradiction hf
          exact h638
      exact h640
  have h646 : RR A E D := «lemma:collinearright» u E D A (by bk) h185 (by bk)
  have h647 : TA A B J E := «lemma:III.16C» J D D E E A B h260 h262 (by bk) h646
  have h648 : TA B C J F := «lemma:III.16C» J D D E F B C h260 h264 h169 h193
  have h649 : TA C A J G := «lemma:III.16C» J D D E G C A h260 h265 h642 h206
  exact ⟨J, D, E, F, G, (show (CI J D D E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C A J G) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G A) by bk)⟩

end Euclid
