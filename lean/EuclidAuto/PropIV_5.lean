import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_8_3
import EuclidAuto.L_9_5
import EuclidAuto.L_EuclidOriginal
import EuclidAuto.L_NChelper
import EuclidAuto.L_acuteplusacute
import EuclidAuto.L_acuteplusright
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_anglesofrightareacute
import EuclidAuto.L_anglesumswap
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_extensionunique
import EuclidAuto.L_halfangleisacute
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray1
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.Prop09
import EuclidAuto.Prop10
import EuclidAuto.Prop11B
import EuclidAuto.Prop15
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.5» (A B C : 𝕄) (h1 : NC A B C) :
    ∃ X J, (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (EE X A X B) ∧ (EE X A X C) := by
  obtain ⟨Q, h5⟩ := «proposition:09» B A C (by bk)
  obtain ⟨U, V, h8⟩ := (show IA B A C Q by bk)
  have h12 : NC Q A C := «lemma:equalanglesNC» B A Q Q A C (by bk)
  have h14 : NC B A Q := «lemma:equalanglesNC» Q A C B A Q (by bk)
  have h20 : RA A Q Q := «lemma:ray4» A Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h21 : EA B A Q U A Q := «lemma:equalangleshelper» B A Q B A Q U Q (by bk) (by bk) h20
  have h22 : EA Q A C Q A V := «lemma:equalangleshelper» Q A C Q A C Q V (by bk) h20 (by bk)
  have h23 : AS B A Q Q A C U A V := ⟨Q, h21, h22, (show BE U Q V by bk)⟩
  have h24 : AC B A Q := «lemma:halfangleisacute» B A Q Q A C U A V h23 (by bk)
  obtain ⟨K, L, M, h25⟩ := id h24
  have h29 : EA B A Q C A Q := «lemma:equalanglestransitive» B A Q Q A C C A Q (by bk) (by bk)
  obtain ⟨D, h31⟩ := «proposition:10» A B (by bk)
  obtain ⟨E, h34⟩ := «proposition:10» A C (by bk)
  have h37 : RA A B D := «lemma:ray4» A D B (Or.inl (show BE A D B by bk)) (by bk)
  have h38 : RA A C E := «lemma:ray4» A E C (Or.inl (show BE A E C by bk)) (by bk)
  have h39 : EA B A Q D A Q := «lemma:equalangleshelper» B A Q B A Q D Q (by bk) h37 h20
  have h41 : AO D A Q K L M := «lemma:angleorderrespectscongruence2» B A Q K L M D A Q (by bk) (by bk)
  have h42 : AC D A Q := ⟨K, L, M, (show RR K L M by bk), h41⟩
  have h45 : EA C A Q E A Q := «lemma:equalangleshelper» C A Q C A Q E Q (by bk) h38 h20
  have h47 : EA E A Q B A Q := «lemma:equalanglestransitive» E A Q C A Q B A Q (by bk) (by bk)
  have h48 : AO E A Q K L M := «lemma:angleorderrespectscongruence2» B A Q K L M E A Q (by bk) h47
  have h49 : AC E A Q := ⟨K, L, M, (show RR K L M by bk), h48⟩
  obtain ⟨q, h51⟩ := «lemma:extension» Q A Q A (by bk) (by bk)
  have h53 : CO Q A q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE Q A q by bk)))))
  have h59 : CO A Q A := Or.inr (Or.inl (show A = A by bk))
  have h60 : NC A q B := «lemma:NChelper» A Q B A q (by bk) h59 (by bk) (by bk)
  have h63 : NC A q C := «lemma:NChelper» A Q C A q (by bk) h59 (by bk) (by bk)
  obtain ⟨P, h67⟩ := «proposition:11B» B D A q (by bk) (by bk)
  obtain ⟨S, h70⟩ := (show OS P B A q by bk)
  have h74 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h75 : SS P Q B A := ⟨q, S, A, (show CO B A S by bk), h74, (show BE P S q by bk), (show BE Q A q by bk), (show NC B A P by bk), h14⟩
  have h76 : SS P Q A B := «lemma:samesideflip» P Q B A h75
  have h77 : CO A B D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A D B by bk))))))
  have h79 : SS P Q A D := «lemma:samesidecollinear» P Q A B D h76 h77 (by bk)
  have h80 : SS P Q D A := «lemma:samesideflip» P Q A D h79
  have h82 : NC B D P := «lemma:rightangleNC» B D P (by bk)
  obtain ⟨p, h85⟩ := «lemma:extension» P D P D (by bk) (by bk)
  have h88 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h89 : CO B D A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B D A by bk)))))
  have h91 : NC D A P := «lemma:NChelper» B D P D A h82 h88 h89 (by bk)
  have h92 : CO D A D := Or.inr (Or.inl (show D = D by bk))
  have h93 : OS P D A p := ⟨D, (show BE P D p by bk), h92, h91⟩
  have h94 : OS Q D A p := «lemma:planeseparation» Q P D A p (by bk) h93
  have h95 : OS p D A Q := «lemma:oppositesidesymmetric» Q D A p h94
  have h97 : RR A D P := «lemma:collinearright» B D P A (by bk) h89 (by bk)
  have h98 : RR P D A := «lemma:8.2» A D P h97
  obtain ⟨k, l, m, h99⟩ := «lemma:acuteplusright» D A Q P D A h42 h98
  have h100 : AS P D A D A Q k l m := «lemma:anglesumswap» D A Q P D A k l m h99
  obtain ⟨G, h101⟩ := «lemma:EuclidOriginal» p D P q A Q k l m (by bk) (by bk) h95 h100
  have h104 : RA D P G := ⟨p, (show BE p D G by bk), (show BE p D P by bk)⟩
  have h105 : RR A D G := «lemma:8.3» A D P G h97 h104
  have h106 : RA A Q G := ⟨q, (show BE q A G by bk), (show BE q A Q by bk)⟩
  obtain ⟨R, h108⟩ := «proposition:11B» C E A q (by bk) (by bk)
  obtain ⟨N, h111⟩ := (show OS R C A q by bk)
  have h115 : CO C A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h116 : SS R Q C A := ⟨q, N, A, (show CO C A N by bk), h115, (show BE R N q by bk), (show BE Q A q by bk), (show NC C A R by bk), (show NC C A Q by bk)⟩
  have h117 : SS R Q A C := «lemma:samesideflip» R Q C A h116
  have h118 : CO A C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A E C by bk))))))
  have h120 : SS R Q A E := «lemma:samesidecollinear» R Q A C E h117 h118 (by bk)
  have h121 : SS R Q E A := «lemma:samesideflip» R Q A E h120
  have h123 : NC C E R := «lemma:rightangleNC» C E R (by bk)
  obtain ⟨r, h126⟩ := «lemma:extension» R E R E (by bk) (by bk)
  have h129 : CO C E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h130 : CO C E A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C E A by bk)))))
  have h132 : NC E A R := «lemma:NChelper» C E R E A h123 h129 h130 (by bk)
  have h133 : CO E A E := Or.inr (Or.inl (show E = E by bk))
  have h134 : OS R E A r := ⟨E, (show BE R E r by bk), h133, h132⟩
  have h135 : OS Q E A r := «lemma:planeseparation» Q R E A r (by bk) h134
  have h136 : OS r E A Q := «lemma:oppositesidesymmetric» Q E A r h135
  have h138 : RR A E R := «lemma:collinearright» C E R A (by bk) h130 (by bk)
  have h139 : RR R E A := «lemma:8.2» A E R h138
  obtain ⟨n, o, s, h140⟩ := «lemma:acuteplusright» E A Q R E A h49 h139
  have h141 : AS R E A E A Q n o s := «lemma:anglesumswap» E A Q R E A n o s h140
  obtain ⟨H, h142⟩ := «lemma:EuclidOriginal» r E R q A Q n o s (by bk) (by bk) h136 h141
  have h145 : RA E R H := ⟨r, (show BE r E H by bk), (show BE r E R by bk)⟩
  have h146 : RR A E H := «lemma:8.3» A E R H h138 h145
  have h147 : RA A Q H := ⟨q, (show BE q A H by bk), (show BE q A Q by bk)⟩
  have h148 : RA A G H := «lemma:ray3» A Q G H h106 h147
  have h149 : (BE A H G) ∨ (G = H) ∨ (BE A G H) := «lemma:ray1» A G H h148
  have h150 : (AC D A G) ∧ (AC D G A) ∧ (AC G A D) ∧ (AC A G D) := «lemma:anglesofrightareacute» A D G h105
  have h152 : (AC E A H) ∧ (AC E H A) ∧ (AC H A E) ∧ (AC A H E) := «lemma:anglesofrightareacute» A E H h146
  have h154 : NC A D G := «lemma:rightangleNC» A D G h105
  have h157 : NC A E H := «lemma:rightangleNC» A E H h146
  have h160 : CO A Q G := «lemma:rayimpliescollinear» A Q G h106
  have h161 : CO A Q H := «lemma:rayimpliescollinear» A Q H h147
  have h164 : RA A D U := «lemma:ray3» A B D U h37 (by bk)
  have h165 : NE A U := «lemma:raystrict» A D U h164
  have h166 : CO A B U := «lemma:rayimpliescollinear» A B U (by bk)
  have h167 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h168 : NC A U Q := «lemma:NChelper» A B Q A U (by bk) h167 h166 h165
  have h170 : CO A Q Q := Or.inr (Or.inr (Or.inl (show Q = Q by bk)))
  have h171 : OS U A Q V := ⟨Q, (show BE U Q V by bk), h170, (show NC A Q U by bk)⟩
  have h172 : OS D A Q V := «lemma:9.5» U A Q V A D h171 h164 h59
  have h173 : OS V A Q D := «lemma:oppositesidesymmetric» D A Q V h172
  have h174 : RA A E V := «lemma:ray3» A C E V h38 (by bk)
  have h175 : OS E A Q D := «lemma:9.5» V A Q D A E h173 h174 h59
  have h176 : OS D A Q E := «lemma:oppositesidesymmetric» E A Q D h175
  obtain ⟨T, h177⟩ := id h176
  have h182 : CO A C A := Or.inr (Or.inl (show A = A by bk))
  have h183 : NC A E Q := «lemma:NChelper» A C Q A E (by bk) h182 h118 (by bk)
  have h286 : ME D G E H := by
    rcases h149 with h186 | h234 | h241
    · have h189 : CO G H T := «lemma:collinear5» A Q G H T (by bk) h160 h161 (by bk)
      have h191 : NC H G E := «lemma:NChelper» A Q E H G (by bk) h161 h160 (by bk)
      have h193 : OS E H G D := ⟨T, (show BE E T D by bk), (show CO H G T by bk), h191⟩
      obtain ⟨O, h194⟩ := «lemma:extension» E H E H (by bk) (by bk)
      have h196 : (EA A H E O H G) ∧ (EA E H G A H O) := «proposition:15» A H G E O h186 (by bk) (by bk)
      obtain ⟨t, u, v, h199⟩ := (show AC A H E by bk)
      have h202 : AO O H G t u v := «lemma:angleorderrespectscongruence2» A H E t u v O H G (by bk) (by bk)
      have h203 : AC O H G := ⟨t, u, v, (show RR t u v by bk), h202⟩
      have h206 : RA G A H := «lemma:ray4» G H A (Or.inl (show BE G H A by bk)) (by bk)
      have h210 : RA G D D := «lemma:ray4» G D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
      have h212 : EA A G D H G D := «lemma:equalangleshelper» A G D A G D H D (by bk) h206 h210
      obtain ⟨w, x, z, h214⟩ := (show AC A G D by bk)
      have h217 : AO H G D w x z := «lemma:angleorderrespectscongruence2» A G D w x z H G D (by bk) (by bk)
      have h218 : AC H G D := ⟨w, x, z, (show RR w x z by bk), h217⟩
      obtain ⟨i, j, y, h219⟩ := «lemma:acuteplusacute» O H G H G D h203 h218
      obtain ⟨I, h220⟩ := «lemma:extension» D G D G (by bk) (by bk)
      obtain ⟨F, h223⟩ := «lemma:EuclidOriginal» E H O I G D i j y (by bk) (by bk) h193 h219
      have h226 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H F by bk)))))
      have h227 : CO I G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE I G D by bk)))))
      have h228 : CO I G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE I G F by bk)))))
      have h230 : CO G D F := «lemma:collinear4» I G D F h227 h228 (by bk)
      have h232 : ME D G E H := ⟨F, (show NE D G by bk), (show NE E H by bk), (show CO D G F by bk), h226⟩
      exact h232
    · have h236 : CO D G G := Or.inr (Or.inr (Or.inl (show G = G by bk)))
      have h238 : CO E H G := Or.inr (Or.inr (Or.inl (show H = G by bk)))
      have h239 : ME D G E H := ⟨G, (show NE D G by bk), (show NE E H by bk), h236, h238⟩
      exact h239
    · have h243 : CO G H T := «lemma:collinear5» A Q G H T (by bk) h160 h161 (by bk)
      have h244 : NC G H D := «lemma:NChelper» A Q D G H (by bk) h160 h161 (by bk)
      have h245 : OS D G H E := ⟨T, (show BE D T E by bk), h243, h244⟩
      obtain ⟨I, h246⟩ := «lemma:extension» D G D G (by bk) (by bk)
      have h248 : (EA A G D I G H) ∧ (EA D G H A G I) := «proposition:15» A G H D I h241 (by bk) (by bk)
      obtain ⟨t, u, v, h251⟩ := (show AC A G D by bk)
      have h254 : AO I G H t u v := «lemma:angleorderrespectscongruence2» A G D t u v I G H (by bk) (by bk)
      have h255 : AC I G H := ⟨t, u, v, (show RR t u v by bk), h254⟩
      have h258 : RA H A G := «lemma:ray4» H G A (Or.inl (show BE H G A by bk)) (by bk)
      have h262 : RA H E E := «lemma:ray4» H E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
      have h264 : EA A H E G H E := «lemma:equalangleshelper» A H E A H E G E (by bk) h258 h262
      obtain ⟨w, x, z, h266⟩ := (show AC A H E by bk)
      have h269 : AO G H E w x z := «lemma:angleorderrespectscongruence2» A H E w x z G H E (by bk) (by bk)
      have h270 : AC G H E := ⟨w, x, z, (show RR w x z by bk), h269⟩
      obtain ⟨i, j, y, h271⟩ := «lemma:acuteplusacute» I G H G H E h255 h270
      obtain ⟨O, h272⟩ := «lemma:extension» E H E H (by bk) (by bk)
      obtain ⟨F, h275⟩ := «lemma:EuclidOriginal» D G I O H E i j y (by bk) (by bk) h245 h271
      have h278 : CO D G F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D G F by bk)))))
      have h279 : CO O H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE O H E by bk)))))
      have h280 : CO O H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE O H F by bk)))))
      have h282 : CO H E F := «lemma:collinear4» O H E F h279 h280 (by bk)
      have h284 : ME D G E H := ⟨F, (show NE D G by bk), (show NE E H by bk), h278, (show CO E H F by bk)⟩
      exact h284
  obtain ⟨X, h287⟩ := id h286
  have h311 : EE X A X B := by
    have hor : (X = D) ∨ (NE X D) := Classical.byCases (fun h : X = D => Or.inl h) (fun h => Or.inr h)
    rcases hor with h293 | h296
    · have h294 : EE X A X B := by have hr := (show EE D A D B by bk); subst h293; exact hr
      exact h294
    · have h297 : RR G D A := «lemma:8.2» A D G h105
      have h298 : RR X D A := «lemma:collinearright» G D A X h297 (by bk) h296
      have h299 : RR A D X := «lemma:8.2» X D A h298
      obtain ⟨W, h300⟩ := id h299
      have h305 : EE D W D B := «cn:congruencetransitive» D A D W D B (by bk) (by bk)
      have h306 : W = B := «lemma:extensionunique» A D W B (by bk) (by bk) h305
      have h308 : EE A X B X := by have hr := (show EE A X W X by bk); subst h306; exact hr
      exact (show EE X A X B by bk)
  have h331 : EE X A X C := by
    have hor : (X = E) ∨ (NE X E) := Classical.byCases (fun h : X = E => Or.inl h) (fun h => Or.inr h)
    rcases hor with h313 | h316
    · have h314 : EE X A X C := by have hr := (show EE E A E C by bk); subst h313; exact hr
      exact h314
    · have h317 : RR H E A := «lemma:8.2» A E H h146
      have h318 : RR X E A := «lemma:collinearright» H E A X h317 (by bk) h316
      have h319 : RR A E X := «lemma:8.2» X E A h318
      obtain ⟨Y, h320⟩ := id h319
      have h325 : EE E Y E C := «cn:congruencetransitive» E A E Y E C (by bk) (by bk)
      have h326 : Y = C := «lemma:extensionunique» A E Y C (by bk) (by bk) h325
      have h328 : EE A X C X := by have hr := (show EE A X Y X by bk); subst h326; exact hr
      exact (show EE X A X C by bk)
  have h338 : NE X A := by
    intro h332
    have h335 : EE A B A A := by have hr := (show EE X B X A by bk); subst h332; exact hr
    have h336 : NE A A := «axiom:nocollapse» A B A A (by bk) h335
    exact h336 (show A = A by bk)
  obtain ⟨J, h339⟩ := «postulate:Euclid3» X A h338
  have h342 : ON B J := ⟨X, A, X, h339, (show EE X B X A by bk), h338⟩
  have h343 : ON C J := ⟨X, A, X, h339, (show EE X C X A by bk), h338⟩
  exact ⟨X, J, (show (CI J X X A) ∧ (ON B J) ∧ (ON C J) ∧ (EE X A X B) ∧ (EE X A X C) by bk)⟩

end Euclid
