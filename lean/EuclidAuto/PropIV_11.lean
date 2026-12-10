import EuclidAuto.Basic
import EuclidAuto.L_III_02converse
import EuclidAuto.L_III_29A
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_angletrichotomy
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_circleNC
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossbar
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_twosides
import EuclidAuto.Prop09
import EuclidAuto.Prop26B
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_21
import EuclidAuto.PropIV_10
import EuclidAuto.PropIV_2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.11» (J O P Q A : 𝕄) (h1 : CI J O P Q) (h2 : ON A J) :
    ∃ B C D E, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E A) ∧ (EA E A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E A) ∧ (CR A C B D) := by
  have h3 : NE O A := «lemma:centernotoncircle» J O P Q A h1 h2
  obtain ⟨F, h4⟩ := «proposition:IV.10» O A h3
  have h8 : (TR O A F) ∧ (EE O A O F) := (show IS O A F by bk)
  have h10 : NC O A F := (show TR O A F by bk)
  obtain ⟨C, D, h11⟩ := «proposition:IV.2» J O P Q A O A F h1 h2 h10
  have h18 : NC C A D := «lemma:equalanglesNC» A O F C A D (by bk)
  have h24 : AS A O F A O F O F A := «lemma:doublesum2» O F A A O F (by bk)
  have h25 : AS C A D C A D O F A := «lemma:anglesumrespectscongruence» A O F A O F O F A C A D C A D h24 (by bk) (by bk)
  have h27 : AS C A D C A D A D C := «lemma:angleaddition2» C A D C A D O F A A D C h25 (by bk)
  have h28 : DA A D C C A D := «lemma:doublesum» C A D A D C h27
  have h29 : AS A O F A O F O A F := «lemma:doublesum2» O A F A O F (by bk)
  have h30 : AS C A D C A D O A F := «lemma:anglesumrespectscongruence» A O F A O F O A F C A D C A D h29 (by bk) (by bk)
  have h32 : AS C A D C A D A C D := «lemma:angleaddition2» C A D C A D O A F A C D h30 (by bk)
  have h33 : DA A C D C A D := «lemma:doublesum» C A D A C D h32
  obtain ⟨x, h34⟩ := «proposition:09» A D C (by bk)
  obtain ⟨g, h, h37⟩ := (show IA A D C x by bk)
  have h41 : RA D g A := «lemma:ray5» D A g (by bk)
  have h42 : RA D h C := «lemma:ray5» D C h (by bk)
  have h43 : CO D A g := «lemma:rayimpliescollinear» D A g (by bk)
  have h44 : CO D C h := «lemma:rayimpliescollinear» D C h (by bk)
  have h45 : NE D g := «lemma:raystrict» D A g (by bk)
  have h46 : NE D h := «lemma:raystrict» D C h (by bk)
  have h48 : CO D A D := Or.inr (Or.inl (show D = D by bk))
  have h49 : CO D C D := Or.inr (Or.inl (show D = D by bk))
  have h51 : NC D g C := «lemma:NChelper» D A C D g (by bk) h48 h43 h45
  have h53 : NC D h g := «lemma:NChelper» D C g D h (by bk) h49 h44 h46
  have h55 : TR g D h := (show NC g D h by bk)
  obtain ⟨y, h56⟩ := «lemma:crossbar» g D h x A C h55 (by bk) h41 h42
  have h59 : IC y J := «proposition:III.02» J O P Q A C y h1 h2 (by bk) (by bk)
  have h63 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h64 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h65 : CO A y C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A y C by bk)))))
  have h69 : NC A y D := «lemma:NChelper» A C D A y (by bk) h63 (by bk) (by bk)
  obtain ⟨k, B, h72⟩ := «postulate:line-circle» J O P Q y D h1 h59 (by bk)
  have h76 : RA D y B := «lemma:ray4» D B y (Or.inr (Or.inr ((show BE D y B by bk)))) (by bk)
  have h77 : RA D y x := «lemma:ray5» D x y (by bk)
  have h78 : RA D x B := «lemma:ray3» D y x B h77 h76
  have h83 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h85 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h86 : EA A D x B D C := «lemma:equalangleshelper» A D x x D C B C (by bk) h78 h83
  have h88 : EA B D C A D B := «lemma:equalangleshelper» B D C A D x A B (by bk) h85 h78
  have h91 : CO D y D := Or.inr (Or.inl (show D = D by bk))
  have h92 : CO D y B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D y B by bk)))))
  have h94 : NC D B A := «lemma:NChelper» D y A D B (by bk) h91 h92 (by bk)
  have h99 : NC C y D := «lemma:NChelper» A C D C y (by bk) h64 (by bk) (by bk)
  have h101 : NC D B C := «lemma:NChelper» D y C D B (by bk) h91 h92 (by bk)
  have h103 : RA D B y := «lemma:ray5» D y B h76
  have h104 : EA A D B A D y := «lemma:equalangleshelper» A D B A D B A y (by bk) h85 h103
  have h107 : EA B D C y D C := «lemma:equalangleshelper» B D C B D C y C (by bk) h103 h83
  have h108 : AS A D B B D C A D C := ⟨y, h104, h107, (show BE A y C by bk)⟩
  have h109 : DA A D C A D B := «lemma:sumofequalsisdouble» A D B B D C A D C (by bk) h108
  have h110 : EA A D B C A D := «lemma:anglebisectorunique» A D C A D B C A D h109 h28
  have h112 : EA B D C C A D := «lemma:equalanglestransitive» B D C A D B C A D (by bk) h110
  obtain ⟨z, h113⟩ := «proposition:09» A C D (by bk)
  obtain ⟨i, j, h116⟩ := (show IA A C D z by bk)
  have h120 : RA C i A := «lemma:ray5» C A i (by bk)
  have h121 : RA C j D := «lemma:ray5» C D j (by bk)
  have h122 : CO C A i := «lemma:rayimpliescollinear» C A i (by bk)
  have h123 : CO C D j := «lemma:rayimpliescollinear» C D j (by bk)
  have h124 : NE C i := «lemma:raystrict» C A i (by bk)
  have h125 : NE C j := «lemma:raystrict» C D j (by bk)
  have h126 : CO C A C := Or.inr (Or.inl (show C = C by bk))
  have h127 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h129 : NC C i D := «lemma:NChelper» C A D C i (by bk) h126 h122 h124
  have h131 : NC C j i := «lemma:NChelper» C D i C j (by bk) h127 h123 h125
  have h133 : TR i C j := (show NC i C j by bk)
  obtain ⟨w, h134⟩ := «lemma:crossbar» i C j z A D h133 (by bk) h120 h121
  have h137 : IC w J := «proposition:III.02» J O P Q A D w h1 h2 (by bk) (by bk)
  have h138 : CO A D A := Or.inr (Or.inl (show A = A by bk))
  have h139 : CO A D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h140 : CO A w D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A w D by bk)))))
  have h144 : NC A w C := «lemma:NChelper» A D C A w (by bk) h138 (by bk) (by bk)
  obtain ⟨l, E, h147⟩ := «postulate:line-circle» J O P Q w C h1 h137 (by bk)
  have h151 : RA C w E := «lemma:ray4» C E w (Or.inr (Or.inr ((show BE C w E by bk)))) (by bk)
  have h152 : RA C w z := «lemma:ray5» C z w (by bk)
  have h153 : RA C z E := «lemma:ray3» C w z E h152 h151
  have h157 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h159 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h160 : EA A C z E C D := «lemma:equalangleshelper» A C z z C D E D (by bk) h153 h157
  have h162 : EA E C D A C E := «lemma:equalangleshelper» E C D A C z A E (by bk) h159 h153
  have h165 : CO C w C := Or.inr (Or.inl (show C = C by bk))
  have h166 : CO C w E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C w E by bk)))))
  have h168 : NC C E A := «lemma:NChelper» C w A C E (by bk) h165 h166 (by bk)
  have h172 : NC D w C := «lemma:NChelper» A D C D w (by bk) h139 (by bk) (by bk)
  have h174 : NC C E D := «lemma:NChelper» C w D C E (by bk) h165 h166 (by bk)
  have h176 : RA C E w := «lemma:ray5» C w E h151
  have h177 : EA A C E A C w := «lemma:equalangleshelper» A C E A C E A w (by bk) h159 h176
  have h180 : EA E C D w C D := «lemma:equalangleshelper» E C D E C D w D (by bk) h176 h157
  have h181 : AS A C E E C D A C D := ⟨w, h177, h180, (show BE A w D by bk)⟩
  have h182 : DA A C D A C E := «lemma:sumofequalsisdouble» A C E E C D A C D (by bk) h181
  have h183 : EA A C E C A D := «lemma:anglebisectorunique» A C D A C E C A D h182 h33
  have h185 : EA E C D C A D := «lemma:equalanglestransitive» E C D A C E C A D (by bk) h183
  have h187 : NC C y D := «lemma:NChelper» A C D C y (by bk) h64 (by bk) (by bk)
  have h189 : NC D B C := «lemma:NChelper» D y C D B (by bk) h91 h92 (by bk)
  have h192 : NC D w C := «lemma:NChelper» A D C D w (by bk) h139 (by bk) (by bk)
  have h194 : NC C E D := «lemma:NChelper» C w D C E (by bk) h165 h166 (by bk)
  have h196 : EE A B C D := «lemma:III.29A» J O P Q D A B A C D h1 (by bk) h2 (by bk) h2 (by bk) (by bk) (by bk) (by bk) h110
  have h197 : EE B C C D := «lemma:III.29A» J O P Q D B C A C D h1 (by bk) (by bk) (by bk) h2 (by bk) (by bk) (by bk) (by bk) h112
  have h198 : EE E D C D := «lemma:III.29A» J O P Q C E D A C D h1 (by bk) (by bk) (by bk) h2 (by bk) (by bk) (by bk) (by bk) h185
  have h199 : EE A E C D := «lemma:III.29A» J O P Q C A E A C D h1 (by bk) h2 (by bk) h2 (by bk) (by bk) (by bk) (by bk) h183
  have h201 : EE A B B C := «lemma:congruencetransitive» A B C D B C h196 (by bk)
  have h205 : EE E D A E := «lemma:congruencetransitive» E D C D A E h198 (by bk)
  have h208 : CO D B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h210 : NC y B A := «lemma:NChelper» D B A y B h94 (by bk) h208 (by bk)
  have h212 : SS y y A B := «lemma:samesidereflexive» A B y (by bk)
  have h213 : CO A A B := Or.inl (show A = A by bk)
  have h215 : RA A y C := «lemma:ray4» A C y (Or.inr (Or.inr ((show BE A y C by bk)))) (by bk)
  have h216 : SS y C A B := «lemma:sameside2» y y A B A C h212 h213 h215
  have h218 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h222 : RA B y D := «lemma:ray4» B D y (Or.inr (Or.inr ((show BE B y D by bk)))) (by bk)
  have h223 : SS C D A B := «lemma:sameside2» C y A B B D (by bk) h218 h222
  have h224 : NC y B C := «lemma:NChelper» D B C y B h189 (by bk) h208 (by bk)
  have h226 : SS y y B C := «lemma:samesidereflexive» B C y (by bk)
  have h227 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h230 : RA C y A := «lemma:ray4» C A y (Or.inr (Or.inr ((show BE C y A by bk)))) (by bk)
  have h231 : SS y A B C := «lemma:sameside2» y y B C C A h226 h227 h230
  have h233 : CO B B C := Or.inl (show B = B by bk)
  have h234 : SS A D B C := «lemma:sameside2» A y B C B D (by bk) h233 h222
  have h236 : SS y y C D := «lemma:samesidereflexive» C D y (by bk)
  have h237 : CO C C D := Or.inl (show C = C by bk)
  have h238 : SS y A C D := «lemma:sameside2» y y C D C A h236 h237 h230
  have h240 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h244 : SS A B C D := «lemma:sameside2» A y C D D B (by bk) h240 (by bk)
  have h247 : SS w w C D := «lemma:samesidereflexive» C D w (by bk)
  have h251 : RA D w A := «lemma:ray4» D A w (Or.inr (Or.inr ((show BE D w A by bk)))) (by bk)
  have h252 : SS w A C D := «lemma:sameside2» w w C D D A h247 h240 h251
  have h254 : SS A E C D := «lemma:sameside2» A w C D C E (by bk) h237 h151
  have h260 : CO E C E := Or.inr (Or.inl (show E = E by bk))
  have h262 : NC w E D := «lemma:NChelper» E C D w E (by bk) (by bk) h260 (by bk)
  have h264 : SS w w E D := «lemma:samesidereflexive» E D w (by bk)
  have h265 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h266 : SS w A E D := «lemma:sameside2» w w E D D A h264 h265 h251
  have h268 : CO E E D := Or.inl (show E = E by bk)
  have h272 : RA E w C := «lemma:ray4» E C w (Or.inr (Or.inr ((show BE E w C by bk)))) (by bk)
  have h273 : SS A C E D := «lemma:sameside2» A w E D E C (by bk) h268 h272
  have h275 : NC w E A := «lemma:NChelper» E C A w E (by bk) (by bk) h260 (by bk)
  have h277 : SS w w E A := «lemma:samesidereflexive» E A w (by bk)
  have h278 : CO E A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h280 : RA A w D := «lemma:ray4» A D w (Or.inr (Or.inr ((show BE A w D by bk)))) (by bk)
  have h281 : SS w D E A := «lemma:sameside2» w w E A A D h277 h278 h280
  have h283 : CO E E A := Or.inl (show E = E by bk)
  have h284 : SS D C E A := «lemma:sameside2» D w E A E C (by bk) h283 h272
  have h286 : EA B A C B D C := «proposition:III.21» J O P Q A B C D (by bk) h2 (by bk) (by bk) (by bk) h234
  have h287 : EA B A C C A D := «lemma:equalanglestransitive» B A C B D C C A D h286 h112
  have h288 : EA A C B A D B := «proposition:III.21» J O P Q C A B D (by bk) (by bk) h2 (by bk) (by bk) h223
  have h289 : EA A C B C A D := «lemma:equalanglestransitive» A C B A D B C A D h288 h110
  have h290 : EA C B D C A D := «proposition:III.21» J O P Q B C D A (by bk) (by bk) (by bk) (by bk) h2 (by bk)
  have h291 : EA C E D C A D := «proposition:III.21» J O P Q E C D A (by bk) (by bk) (by bk) (by bk) h2 (by bk)
  have h292 : EA E D A E C A := «proposition:III.21» J O P Q D E A C (by bk) (by bk) (by bk) h2 (by bk) h284
  have h294 : EA E D A A C E := «lemma:equalanglestransitive» E D A E C A A C E h292 (by bk)
  have h295 : EA E D A C A D := «lemma:equalanglestransitive» E D A A C E C A D h294 h183
  have h296 : SS A C D E := «lemma:samesideflip» A C E D h273
  have h297 : EA D A E D C E := «proposition:III.21» J O P Q A D E C (by bk) h2 (by bk) (by bk) (by bk) h296
  have h300 : EA D A E E C D := «lemma:equalanglestransitive» D A E D C E E C D h297 (by bk)
  have h301 : EA D A E C A D := «lemma:equalanglestransitive» D A E E C D C A D h300 h185
  have h302 : EA D C E C A D := «lemma:equalanglestransitive» D C E E C D C A D (by bk) h185
  have h303 : EE O A P Q := «axiom:circle-center-radius» J O P Q A (by bk) h2
  have h304 : EE O B P Q := «axiom:circle-center-radius» J O P Q B (by bk) (by bk)
  have h305 : EE O E P Q := «axiom:circle-center-radius» J O P Q E (by bk) (by bk)
  have h306 : EE O D P Q := «axiom:circle-center-radius» J O P Q D (by bk) (by bk)
  have h308 : EE O A O B := «lemma:congruencetransitive» O A P Q O B h303 (by bk)
  have h310 : EE O A O E := «lemma:congruencetransitive» O A P Q O E h303 (by bk)
  have h312 : EE O A O D := «lemma:congruencetransitive» O A P Q O D h303 (by bk)
  have h314 : NE P Q := «axiom:nocollapse» O A P Q h3 h303
  have h316 : CO A y A := Or.inr (Or.inl (show A = A by bk))
  have h318 : NC A C B := «lemma:NChelper» A y B A C (by bk) h316 h65 (by bk)
  have h321 : OS B A C D := ⟨y, (show BE B y D by bk), (show CO A C y by bk), h318⟩
  have h323 : SS w w A C := «lemma:samesidereflexive» A C w (by bk)
  have h324 : SS w E A C := «lemma:sameside2» w w A C C E h323 h64 h151
  have h326 : CO A A C := Or.inl (show A = A by bk)
  have h327 : SS E D A C := «lemma:sameside2» E w A C A D (by bk) h326 h280
  have h332 : ¬(B = E) := by
    intro h328
    have h330 : SS B D A C := by subst h328; exact h327
    have h331 : ¬(OS B A C D) := «lemma:samenotopposite» B D A C h330
    exact h331 h321
  have h333 : NE B E := h332
  have h336 : NC A B E := «lemma:circleNC» O A B E h308 h310 (by bk) (by bk) (by bk) h333
  have h338 : (SS E C A B) ∨ (OS E A B C) := «lemma:twosides» A B E C (by bk) (by bk) h336 (by bk)
  have h372 : SS E C A B := by
    rcases h338 with h340 | h343
    · exact (show SS E C A B by bk)
    · have h370 : SS E C A B := by
        have hf : (¬(SS E C A B)) → False := by
          intro h344
          have h345 : OS C A B E := «lemma:oppositesidesymmetric» E A B C h343
          obtain ⟨q, h346⟩ := id h345
          have h349 : IC q J := «proposition:III.02» J O P Q C E q (by bk) (by bk) (by bk) (by bk)
          have h350 : BE A q B := «lemma:III.02converse» J O P Q A B q (by bk) h314 h2 (by bk) (by bk) (by bk) h349
          have h352 : CO A B A := Or.inr (Or.inl (show A = A by bk))
          have h353 : NC A q C := «lemma:NChelper» A B C A q (by bk) h352 (by bk) (by bk)
          have h358 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
          have h359 : AO A C q A C B := ⟨A, q, B, h350, h159, h358, (show EA A C q A C q by bk)⟩
          have h361 : RA C E q := «lemma:ray4» C q E (Or.inl (show BE C q E by bk)) (by bk)
          have h362 : EA A C E A C q := «lemma:equalangleshelper» A C E A C E A q (by bk) h159 h361
          have h364 : EA A C q C A D := «lemma:equalanglestransitive» A C q A C E C A D (by bk) h183
          have h366 : EA A C q A C B := «lemma:equalanglestransitive» A C q C A D A C B h364 (by bk)
          have h368 : AO A C B A C B := «lemma:angleorderrespectscongruence2» A C q A C B A C B h359 (by bk)
          have h369 : ¬(AO A C B A C B) := «lemma:angletrichotomy» A C B A C B h368
          exact h369 h368
        exact Classical.byContradiction hf
      exact h370
  have h373 : EA A E B A C B := «proposition:III.21» J O P Q E A B C (by bk) (by bk) h2 (by bk) (by bk) h372
  have h374 : EA A E B C A D := «lemma:equalanglestransitive» A E B A C B C A D h373 h289
  have h375 : NE E D := («lemma:NCdistinct» E D w (by bk)).1
  have h377 : NC A E D := «lemma:circleNC» O A E D h310 h312 (by bk) (by bk) (by bk) h375
  have h380 : (SS B D A E) ∨ (OS B A E D) := «lemma:twosides» A E B D (by bk) (by bk) (by bk) h377
  have h381 : SS D C A E := «lemma:samesideflip» D C E A h284
  have h382 : EA A D E A C E := «proposition:III.21» J O P Q D A E C (by bk) (by bk) h2 (by bk) (by bk) h381
  have h383 : EA A D E C A D := «lemma:equalanglestransitive» A D E A C E C A D h382 h183
  have h418 : SS B D A E := by
    rcases h380 with h385 | h388
    · exact (show SS B D A E by bk)
    · have h416 : SS B D A E := by
        have hf : (¬(SS B D A E)) → False := by
          intro h389
          have h390 : OS D A E B := «lemma:oppositesidesymmetric» B A E D h388
          obtain ⟨r, h391⟩ := id h390
          have h394 : IC r J := «proposition:III.02» J O P Q D B r (by bk) (by bk) (by bk) (by bk)
          have h395 : BE A r E := «lemma:III.02converse» J O P Q A E r (by bk) h314 h2 (by bk) (by bk) (by bk) h394
          have h398 : CO A E A := Or.inr (Or.inl (show A = A by bk))
          have h399 : NC A r D := «lemma:NChelper» A E D A r h377 h398 (by bk) (by bk)
          have h404 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
          have h405 : AO A D r A D E := ⟨A, r, E, h395, h85, h404, (show EA A D r A D r by bk)⟩
          have h407 : RA D B r := «lemma:ray4» D r B (Or.inl (show BE D r B by bk)) (by bk)
          have h408 : EA A D B A D r := «lemma:equalangleshelper» A D B A D B A r (by bk) h85 h407
          have h410 : EA A D r C A D := «lemma:equalanglestransitive» A D r A D B C A D (by bk) h110
          have h412 : EA A D r A D E := «lemma:equalanglestransitive» A D r C A D A D E h410 (by bk)
          have h414 : AO A D E A D E := «lemma:angleorderrespectscongruence2» A D r A D E A D E h405 (by bk)
          have h415 : ¬(AO A D E A D E) := «lemma:angletrichotomy» A D E A D E h414
          exact h415 h414
        exact Classical.byContradiction hf
      exact h416
  have h419 : EA A B E A D E := «proposition:III.21» J O P Q B A E D (by bk) (by bk) h2 (by bk) (by bk) h418
  have h420 : EA A B E C A D := «lemma:equalanglestransitive» A B E A D E C A D h419 h383
  have h421 : TR B A C := (show NC B A C by bk)
  have h423 : TR C B D := (show NC C B D by bk)
  have h425 : EA B A C C B D := «lemma:equalanglestransitive» B A C C A D C B D h287 (by bk)
  have h427 : EA A C B B D C := «lemma:equalanglestransitive» A C B C A D B D C h289 (by bk)
  have h429 : (EE A C B D) ∧ (EE B C C D) ∧ (EA A B C B C D) := «proposition:26B» B A C C B D h421 h423 h425 h427 (by bk)
  have h431 : TR D C E := (show NC D C E by bk)
  have h433 : EA C B D D C E := «lemma:equalanglestransitive» C B D C A D D C E h290 (by bk)
  have h435 : EA B D C C E D := «lemma:equalanglestransitive» B D C C A D C E D h112 (by bk)
  have h437 : (EE B D C E) ∧ (EE C D D E) ∧ (EA B C D C D E) := «proposition:26B» C B D D C E h423 h431 h433 h435 (by bk)
  have h440 : TR E D A := (show NC E D A by bk)
  have h442 : EA D C E E D A := «lemma:equalanglestransitive» D C E C A D E D A h302 (by bk)
  have h444 : EA C E D D A E := «lemma:equalanglestransitive» C E D C A D D A E h291 (by bk)
  have h446 : (EE C E D A) ∧ (EE D E E A) ∧ (EA C D E D E A) := «proposition:26B» D C E E D A h431 h440 h442 h444 (by bk)
  have h448 : TR A E B := (show NC A E B by bk)
  have h450 : EA E D A A E B := «lemma:equalanglestransitive» E D A C A D A E B h295 (by bk)
  have h454 : EA E B A C A D := «lemma:equalanglestransitive» E B A A B E C A D (by bk) h420
  have h456 : EA D A E E B A := «lemma:equalanglestransitive» D A E C A D E B A h301 (by bk)
  have h458 : (EE D A E B) ∧ (EE E A A B) ∧ (EA D E A E A B) := «proposition:26B» E D A A E B h440 h448 h450 h456 (by bk)
  have h464 : EA E A B C D E := «lemma:equalanglestransitive» E A B D E A C D E (by bk) (by bk)
  have h465 : EA E A B B C D := «lemma:equalanglestransitive» E A B C D E B C D h464 (by bk)
  have h466 : EA E A B A B C := «lemma:equalanglestransitive» E A B B C D A B C h465 (by bk)
  have h468 : CR A C B D := ⟨y, (show BE A y C by bk), (show BE B y D by bk)⟩
  exact ⟨B, C, D, E, (show (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E A) ∧ (EA E A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E A) ∧ (CR A C B D) by bk)⟩

end Euclid
