import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_IV_3A
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_anglesubtraction
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_crossbar2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.L_extension
import EuclidAuto.L_inequalitysymmetric
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidereflexive
import EuclidAuto.L_supplements
import EuclidAuto.Prop05
import EuclidAuto.Prop11
import EuclidAuto.Prop16
import EuclidAuto.Prop23B
import EuclidAuto.Prop23C
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.3» (J K P Q B D E F : 𝕄) (h1 : CI J K P Q) (h2 : ON B J) (h3 : NC D E F) :
    ∃ A C L M N, (ON A J) ∧ (ON C J) ∧ (TA L M J A) ∧ (TA M N J B) ∧ (TA N L J C) ∧ (BE L A M) ∧ (BE M B N) ∧ (BE N C L) ∧ (EA L M N D E F) ∧ (EA L N M D F E) ∧ (EA M L N E D F) := by
  have h4 : NE K B := «lemma:centernotoncircle» J K P Q B h1 h2
  have h5 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h2
  have h6 : NE P Q := «axiom:nocollapse» K B P Q h4 h5
  have h9 : NE D F := («lemma:NCdistinct» D E F h3).2.2.1
  obtain ⟨g, h11⟩ := «lemma:extension» F E F E (by bk) (by bk)
  obtain ⟨h, h13⟩ := «lemma:extension» E F E F (by bk) (by bk)
  have h16 : CO F E g := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F E g by bk)))))
  have h18 : CO F E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h20 : NC E g D := «lemma:NChelper» F E D E g (by bk) h18 h16 (by bk)
  have h23 : CO E F h := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E F h by bk)))))
  have h25 : CO E F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h27 : NC F h D := «lemma:NChelper» E F D F h (by bk) h25 h23 (by bk)
  obtain ⟨o, h29⟩ := «lemma:extension» K B K B h4 h4
  obtain ⟨r, h31⟩ := «proposition:11» K B o (by bk)
  have h32 : NC K B r := «lemma:rightangleNC» K B r h31
  obtain ⟨a, y, h33⟩ := «proposition:23C» K B D E g r h4 (by bk) h32
  have h38 : NC a K y := «lemma:equalanglesNC» D E g a K y (by bk)
  have h42 : RA K a a := «lemma:ray4» K a a (Or.inr (Or.inl (show a = a by bk))) (by bk)
  have h43 : RA K y B := «lemma:ray5» K B y (by bk)
  have h44 : EA D E g a K B := «lemma:equalangleshelper» D E g a K y a B (by bk) h42 h43
  obtain ⟨A, h45⟩ := «lemma:layoff» K a P Q (by bk) h6
  have h48 : ON A J := ⟨P, Q, K, h1, (show EE K A P Q by bk), h6⟩
  have h51 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl (show B = B by bk))) h4
  have h52 : EA D E g A K B := «lemma:equalangleshelper» D E g a K B A B h44 (by bk) h51
  have h54 : NC A K B := «lemma:equalanglesNC» D E g A K B h52
  obtain ⟨c, z, h55⟩ := «proposition:23B» K B D F h r h4 (by bk) h32
  have h60 : NC c K z := «lemma:equalanglesNC» D F h c K z (by bk)
  have h64 : RA K c c := «lemma:ray4» K c c (Or.inr (Or.inl (show c = c by bk))) (by bk)
  have h65 : RA K z B := «lemma:ray5» K B z (by bk)
  have h66 : EA D F h c K B := «lemma:equalangleshelper» D F h c K z c B (by bk) h64 h65
  obtain ⟨C, h67⟩ := «lemma:layoff» K c P Q (by bk) h6
  have h70 : ON C J := ⟨P, Q, K, h1, (show EE K C P Q by bk), h6⟩
  have h71 : EA D F h C K B := «lemma:equalangleshelper» D F h c K B C B h66 (by bk) h51
  have h73 : NC C K B := «lemma:equalanglesNC» D F h C K B h71
  have h75 : CO K K B := Or.inl (show K = K by bk)
  have h77 : SS r A K B := «lemma:sameside2» r a K B K A (by bk) h75 (by bk)
  obtain ⟨e, h79⟩ := (show OS c K B r by bk)
  have h81 : SS c c K B := «lemma:samesidereflexive» K B c (by bk)
  have h82 : SS c C K B := «lemma:sameside2» c c K B K C h81 h75 (by bk)
  have h84 : OS C K B r := «lemma:planeseparation» C c K B r (by bk) (by bk)
  have h85 : OS r K B C := «lemma:oppositesidesymmetric» C K B r h84
  have h86 : OS A K B C := «lemma:planeseparation» A r K B C (by bk) h85
  obtain ⟨i, h88⟩ := «lemma:extension» A K A K (by bk) (by bk)
  have h94 : NE E D := «lemma:inequalitysymmetric» D E (by bk)
  have h96 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl (show D = D by bk))) h94
  have h98 : SU g E D D F := ⟨h96, (show BE g E F by bk)⟩
  have h99 : SU A K B B i := ⟨h51, (show BE A K i by bk)⟩
  have h101 : EA A K B g E D := «lemma:equalanglestransitive» A K B D E g g E D (by bk) (by bk)
  have h102 : EA B K i D E F := «lemma:supplements» A K B g E D B i D F h101 h99 h98
  have h103 : TR D E F := h3
  have h104 : (AO E D F D F h) ∧ (AO F E D D F h) := «proposition:16» D E F h h103 (by bk)
  have h106 : AO D E F D F h := «lemma:angleorderrespectscongruence2» F E D D F h D E F (by bk) (by bk)
  have h107 : AO B K i D F h := «lemma:angleorderrespectscongruence2» D E F D F h B K i h106 h102
  have h110 : EA B K C D F h := «lemma:equalanglestransitive» B K C C K B D F h (by bk) (by bk)
  have h111 : AO B K i B K C := «lemma:angleorderrespectscongruence» B K i D F h B K C h107 h110
  have h112 : CO K B K := Or.inr (Or.inl (show K = K by bk))
  have h114 : OS A K B i := ⟨K, (show BE A K i by bk), h112, (show NC K B A by bk)⟩
  have h115 : OS C K B A := «lemma:oppositesidesymmetric» A K B C h86
  obtain ⟨j, h116⟩ := id h115
  have h120 : OS i K B A := «lemma:oppositesidesymmetric» A K B i h114
  obtain ⟨k, h121⟩ := id h120
  have h125 : SS i C K B := ⟨A, k, j, (show CO K B k by bk), (show CO K B j by bk), (show BE i k A by bk), (show BE C j A by bk), (show NC K B i by bk), (show NC K B C by bk)⟩
  have h129 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  obtain ⟨x, h130⟩ := «lemma:crossbar2» B K i C B C h111 h125 h51 h129
  have h134 : CO A K i := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A K i by bk)))))
  have h135 : CO K i x := «lemma:rayimpliescollinear» K i x (by bk)
  have h141 : CO K x A := «lemma:collinear4» i K x A (by bk) (by bk) (by bk)
  have h144 : OS B K A C := ⟨x, (show BE B x C by bk), (show CO K A x by bk), (show NC K A B by bk)⟩
  have h145 : OS C K A B := «lemma:oppositesidesymmetric» B K A C h144
  obtain ⟨l, h146⟩ := id h145
  obtain ⟨n, h149⟩ := «lemma:extension» C K C K (by bk) (by bk)
  have h157 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h159 : SU h F D D E := ⟨h157, (show BE h F E by bk)⟩
  have h160 : SU C K B B n := ⟨h51, (show BE C K n by bk)⟩
  have h162 : EA C K B h F D := «lemma:equalanglestransitive» C K B D F h h F D (by bk) (by bk)
  have h163 : EA B K n D F E := «lemma:supplements» C K B h F D B n D E h162 h160 h159
  have h164 : TR D F E := (show NC D F E by bk)
  have h165 : (AO F D E D E g) ∧ (AO E F D D E g) := «proposition:16» D F E g h164 (by bk)
  have h167 : AO D F E D E g := «lemma:angleorderrespectscongruence2» E F D D E g D F E (by bk) (by bk)
  have h168 : AO B K n D E g := «lemma:angleorderrespectscongruence2» D F E D E g B K n h167 h163
  have h171 : EA B K A D E g := «lemma:equalanglestransitive» B K A A K B D E g (by bk) (by bk)
  have h172 : AO B K n B K A := «lemma:angleorderrespectscongruence» B K n D E g B K A h168 h171
  have h173 : CO K B K := Or.inr (Or.inl (show K = K by bk))
  have h175 : OS C K B n := ⟨K, (show BE C K n by bk), h173, (show NC K B C by bk)⟩
  have h176 : OS A K B C := «lemma:oppositesidesymmetric» C K B A h115
  obtain ⟨p, h177⟩ := id h176
  have h181 : OS n K B C := «lemma:oppositesidesymmetric» C K B n h175
  obtain ⟨q, h182⟩ := id h181
  have h186 : SS n A K B := ⟨C, q, p, (show CO K B q by bk), (show CO K B p by bk), (show BE n q C by bk), (show BE A p C by bk), (show NC K B n by bk), (show NC K B A by bk)⟩
  have h190 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  obtain ⟨t, h191⟩ := «lemma:crossbar2» B K n A B A h172 h186 h51 h190
  have h195 : CO C K n := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K n by bk)))))
  have h196 : CO K n t := «lemma:rayimpliescollinear» K n t (by bk)
  have h202 : CO K t C := «lemma:collinear4» n K t C (by bk) (by bk) (by bk)
  have h205 : OS B K C A := ⟨t, (show BE B t A by bk), (show CO K C t by bk), (show NC K C B by bk)⟩
  have h206 : OS A K C B := «lemma:oppositesidesymmetric» B K C A h205
  obtain ⟨f, h207⟩ := id h206
  obtain ⟨M, u, h209⟩ := «lemma:IV.3A» J K P Q A B h1 h48 h2 h54
  obtain ⟨N, v, h216⟩ := «lemma:IV.3A» J K P Q C B h1 h70 h2 h73
  obtain ⟨L, w, h224⟩ := «lemma:IV.3A» J K P Q C A h1 h70 h48 (by bk)
  have h231 : CO A M L := «lemma:erectedperpendicularunique3» K A M L (by bk) (by bk)
  have h242 : CO K A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h243 : CO K K A := Or.inl (show K = K by bk)
  have h244 : NC K A M := «lemma:rightangleNC» K A M (by bk)
  have h245 : SS B B K A := «lemma:samesidereflexive» K A B (by bk)
  have h247 : RA A B u := «lemma:ray4» A u B (Or.inl (show BE A u B by bk)) (by bk)
  have h248 : SS B u K A := «lemma:sameside2» B B K A A u h245 h242 h247
  have h250 : RA K u M := «lemma:ray4» K M u (Or.inr (Or.inr ((show BE K u M by bk)))) (by bk)
  have h251 : SS B M K A := «lemma:sameside2» B u K A K M h248 h243 h250
  have h254 : RA A C w := «lemma:ray4» A w C (Or.inl (show BE A w C by bk)) (by bk)
  have h255 : SS C C K A := «lemma:samesidereflexive» K A C (by bk)
  have h256 : SS C w K A := «lemma:sameside2» C C K A A w h255 h242 h254
  have h258 : RA K w L := «lemma:ray4» K L w (Or.inr (Or.inr ((show BE K w L by bk)))) (by bk)
  have h259 : SS C L K A := «lemma:sameside2» C w K A K L h256 h243 h258
  have h261 : OS M K A C := «lemma:planeseparation» M B K A C (by bk) h144
  have h262 : OS C K A M := «lemma:oppositesidesymmetric» M K A C h261
  have h264 : OS L K A M := «lemma:planeseparation» L C K A M (by bk) h262
  have h265 : OS M K A L := «lemma:oppositesidesymmetric» L K A M h264
  obtain ⟨s, h266⟩ := id h265
  have h269 : CO M s L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M s L by bk)))))
  have h274 : CO M L M := Or.inr (Or.inl (show M = M by bk))
  have h281 : s = A := by
    have hf : (NE s A) → False := by
      intro h275
      have h276 : CO s A M := «lemma:collinear5» M L s A M (by bk) (by bk) (by bk) h274
      have h278 : CO A M K := «lemma:collinear4» s A M K h276 (by bk) h275
      exact nc_co_false (show NC K A M by bk) (show CO K A M by bk)
    exact Classical.byContradiction hf
  have h282 : BE M A L := by have hr := (show BE M s L by bk); subst h281; exact hr
  have h283 : CO B M N := «lemma:erectedperpendicularunique3» K B M N (by bk) (by bk)
  have h284 : CO K B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h285 : NC K B M := «lemma:rightangleNC» K B M (by bk)
  have h286 : SS A A K B := «lemma:samesidereflexive» K B A (by bk)
  have h289 : RA B A u := «lemma:ray4» B u A (Or.inl (show BE B u A by bk)) (by bk)
  have h290 : SS A u K B := «lemma:sameside2» A A K B B u h286 h284 h289
  have h291 : SS A M K B := «lemma:sameside2» A u K B K M h290 h75 h250
  have h294 : RA B C v := «lemma:ray4» B v C (Or.inl (show BE B v C by bk)) (by bk)
  have h295 : SS C C K B := «lemma:samesidereflexive» K B C (by bk)
  have h296 : SS C v K B := «lemma:sameside2» C C K B B v h295 h284 h294
  have h298 : RA K v N := «lemma:ray4» K N v (Or.inr (Or.inr ((show BE K v N by bk)))) (by bk)
  have h299 : SS C N K B := «lemma:sameside2» C v K B K N h296 h75 h298
  have h301 : OS M K B C := «lemma:planeseparation» M A K B C (by bk) h176
  have h302 : OS C K B M := «lemma:oppositesidesymmetric» M K B C h301
  have h304 : OS N K B M := «lemma:planeseparation» N C K B M (by bk) h302
  have h305 : OS M K B N := «lemma:oppositesidesymmetric» N K B M h304
  obtain ⟨m, h307⟩ := id h305
  have h310 : CO M m N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M m N by bk)))))
  have h315 : CO M N M := Or.inr (Or.inl (show M = M by bk))
  have h322 : m = B := by
    have hf : (NE m B) → False := by
      intro h316
      have h317 : CO m B M := «lemma:collinear5» M N m B M (by bk) (by bk) (by bk) h315
      have h319 : CO B M K := «lemma:collinear4» m B M K h317 (by bk) h316
      exact nc_co_false (show NC K B M by bk) (show CO K B M by bk)
    exact Classical.byContradiction hf
  have h323 : BE M B N := by have hr := (show BE M m N by bk); subst h322; exact hr
  have h324 : CO C N L := «lemma:erectedperpendicularunique3» K C N L (by bk) (by bk)
  have h326 : CO K C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h327 : CO K K C := Or.inl (show K = K by bk)
  have h328 : NC K C N := «lemma:rightangleNC» K C N (by bk)
  have h330 : SS B B K C := «lemma:samesidereflexive» K C B (by bk)
  have h332 : RA C B v := «lemma:ray4» C v B (Or.inl (show BE C v B by bk)) (by bk)
  have h333 : SS B v K C := «lemma:sameside2» B B K C C v h330 h326 h332
  have h334 : SS B N K C := «lemma:sameside2» B v K C K N h333 h327 h298
  have h336 : RA C A w := «lemma:ray4» C w A (Or.inl (show BE C w A by bk)) (by bk)
  have h337 : SS A A K C := «lemma:samesidereflexive» K C A (by bk)
  have h338 : SS A w K C := «lemma:sameside2» A A K C C w h337 h326 h336
  have h339 : SS A L K C := «lemma:sameside2» A w K C K L h338 h327 h258
  have h341 : OS N K C A := «lemma:planeseparation» N B K C A (by bk) h205
  have h342 : OS A K C N := «lemma:oppositesidesymmetric» N K C A h341
  have h344 : OS L K C N := «lemma:planeseparation» L A K C N (by bk) h342
  have h345 : OS N K C L := «lemma:oppositesidesymmetric» L K C N h344
  obtain ⟨G, h347⟩ := id h345
  have h350 : CO N G L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE N G L by bk)))))
  have h355 : CO N L N := Or.inr (Or.inl (show N = N by bk))
  have h362 : G = C := by
    have hf : (NE G C) → False := by
      intro h356
      have h357 : CO G C N := «lemma:collinear5» N L G C N (by bk) (by bk) (by bk) h355
      have h359 : CO C N K := «lemma:collinear4» G C N K h357 (by bk) h356
      exact nc_co_false (show NC K C N by bk) (show CO K C N by bk)
    exact Classical.byContradiction hf
  have h363 : BE N C L := by have hr := (show BE N G L by bk); subst h362; exact hr
  have h364 : RR L A K := «lemma:8.2» K A L (by bk)
  have h366 : TA L M J A := «lemma:III.16C» J K P Q A L M h1 h48 (by bk) h364
  have h367 : RR M B K := «lemma:8.2» K B M (by bk)
  have h368 : TA M N J B := «lemma:III.16C» J K P Q B M N h1 h2 h323 h367
  have h369 : RR N C K := «lemma:8.2» K C N (by bk)
  have h370 : TA N L J C := «lemma:III.16C» J K P Q C N L h1 h70 h363 h369
  have h371 : NC A u K := «lemma:rightangleNC» A u K (by bk)
  have h375 : TR K A u := (show NC K A u by bk)
  have h376 : AS u K A K A u K u B := «proposition:32» K A u B h375 (by bk)
  have h378 : TR K M A := (show NC K M A by bk)
  have h379 : AS A K M K M A K A L := «proposition:32» K M A L h378 h282
  have h380 : CO A u B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A u B by bk)))))
  have h383 : RR B u K := «lemma:collinearright» A u K B (by bk) h380 (by bk)
  have h384 : RR K u B := «lemma:8.2» B u K h383
  have h385 : EA K u B K A L := «lemma:Euclid4» K u B K A L h384 (by bk)
  have h388 : RA K M u := «lemma:ray5» K u M h250
  have h389 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h390 : EA M K A u K A := «lemma:equalangleshelper» M K A M K A u A (by bk) h388 h389
  have h393 : EA u K A A K M := «lemma:equalanglestransitive» u K A M K A A K M (by bk) (by bk)
  have h395 : AS A K M K A u K u B := «lemma:anglesumrespectscongruence» u K A K A u K u B A K M K A u h376 h393 (by bk)
  have h396 : AS A K M K A u K A L := «lemma:anglesumcongruence» A K M K A u K u B K A L h395 h385
  have h397 : EA K M A K A u := «lemma:anglesubtraction» A K M K M A K A L K A u h379 h396
  have h400 : RA M K u := «lemma:ray4» M u K (Or.inl (show BE M u K by bk)) (by bk)
  have h405 : RA M A A := «lemma:ray4» M A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h406 : EA A M K A M u := «lemma:equalangleshelper» A M K A M K A u (by bk) h405 h400
  have h407 : NC K B M := «lemma:rightangleNC» K B M (by bk)
  have h412 : RA M B B := «lemma:ray4» M B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h413 : EA K M B u M B := «lemma:equalangleshelper» K M B K M B u B (by bk) h400 h412
  have h414 : AS A M K K M B A M B := ⟨u, h406, h413, (show BE A u B by bk)⟩
  have h417 : EA K M B A M K := «lemma:equalanglestransitive» K M B B M K A M K (by bk) (by bk)
  have h418 : AS A M K A M K A M B := «lemma:anglesumrespectscongruence» A M K K M B A M B A M K A M K h414 (by bk) h417
  have h420 : TR B A K := (show NC B A K by bk)
  have h421 : AS K B A B A K B K i := «proposition:32» B A K i h420 (by bk)
  have h422 : TR K A B := (show NC K A B by bk)
  have h423 : EE K A K B := «lemma:radiiequal» J K P Q A B h1 h48 h2
  have h424 : IS K A B := ⟨h422, h423⟩
  have h425 : EA K A B K B A := «proposition:05» K A B h424
  have h428 : AS K A B K A B B K i := «lemma:anglesumrespectscongruence» K B A B A K B K i K A B K A B h421 (by bk) (by bk)
  have h430 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h431 : RA A u B := «lemma:ray5» A B u h247
  have h432 : EA K A u K A B := «lemma:equalangleshelper» K A u K A u K B (by bk) h430 h431
  have h434 : EA A M K K A u := «lemma:equalanglestransitive» A M K K M A K A u (by bk) h397
  have h435 : EA A M K K A B := «lemma:equalanglestransitive» A M K K A u K A B h434 h432
  have h437 : EA B K i A M B := «lemma:angleaddition» K A B K A B B K i A M K A M K A M B h428 (by bk) (by bk) h418
  have h439 : EA A M B D E F := «lemma:equalanglestransitive» A M B B K i D E F (by bk) h102
  have h441 : RA M A L := «lemma:ray4» M L A (Or.inr (Or.inr (h282))) (by bk)
  have h444 : RA M B N := «lemma:ray4» M N B (Or.inr (Or.inr (h323))) (by bk)
  have h445 : NC A M B := «lemma:equalanglesNC» B K i A M B h437
  have h447 : EA A M B L M N := «lemma:equalangleshelper» A M B A M B L N (by bk) h441 h444
  have h449 : EA L M N D E F := «lemma:equalanglestransitive» L M N A M B D E F (by bk) h439
  have h450 : NC C v K := «lemma:rightangleNC» C v K (by bk)
  have h454 : TR K C v := (show NC K C v by bk)
  have h455 : AS v K C K C v K v B := «proposition:32» K C v B h454 (by bk)
  have h457 : TR K N C := (show NC K N C by bk)
  have h458 : AS C K N K N C K C L := «proposition:32» K N C L h457 h363
  have h459 : CO C v B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C v B by bk)))))
  have h462 : RR B v K := «lemma:collinearright» C v K B (by bk) h459 (by bk)
  have h463 : RR K v B := «lemma:8.2» B v K h462
  have h464 : EA K v B K C L := «lemma:Euclid4» K v B K C L h463 (by bk)
  have h467 : RA K N v := «lemma:ray5» K v N h298
  have h468 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h469 : EA N K C v K C := «lemma:equalangleshelper» N K C N K C v C (by bk) h467 h468
  have h472 : EA v K C C K N := «lemma:equalanglestransitive» v K C N K C C K N (by bk) (by bk)
  have h474 : AS C K N K C v K v B := «lemma:anglesumrespectscongruence» v K C K C v K v B C K N K C v h455 h472 (by bk)
  have h475 : AS C K N K C v K C L := «lemma:anglesumcongruence» C K N K C v K v B K C L h474 h464
  have h476 : EA K N C K C v := «lemma:anglesubtraction» C K N K N C K C L K C v h458 h475
  have h479 : RA N K v := «lemma:ray4» N v K (Or.inl (show BE N v K by bk)) (by bk)
  have h484 : RA N C C := «lemma:ray4» N C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h485 : EA C N K C N v := «lemma:equalangleshelper» C N K C N K C v (by bk) h484 h479
  have h486 : NC K B N := «lemma:rightangleNC» K B N (by bk)
  have h491 : RA N B B := «lemma:ray4» N B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h492 : EA K N B v N B := «lemma:equalangleshelper» K N B K N B v B (by bk) h479 h491
  have h493 : AS C N K K N B C N B := ⟨v, h485, h492, (show BE C v B by bk)⟩
  have h496 : EA K N B C N K := «lemma:equalanglestransitive» K N B B N K C N K (by bk) (by bk)
  have h497 : AS C N K C N K C N B := «lemma:anglesumrespectscongruence» C N K K N B C N B C N K C N K h493 (by bk) h496
  have h499 : TR B C K := (show NC B C K by bk)
  have h500 : AS K B C B C K B K n := «proposition:32» B C K n h499 (by bk)
  have h501 : TR K C B := (show NC K C B by bk)
  have h502 : EE K C K B := «lemma:radiiequal» J K P Q C B h1 h70 h2
  have h503 : IS K C B := ⟨h501, h502⟩
  have h504 : EA K C B K B C := «proposition:05» K C B h503
  have h507 : AS K C B K C B B K n := «lemma:anglesumrespectscongruence» K B C B C K B K n K C B K C B h500 (by bk) (by bk)
  have h509 : RA C K K := «lemma:ray4» C K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h510 : RA C v B := «lemma:ray5» C B v h332
  have h511 : EA K C v K C B := «lemma:equalangleshelper» K C v K C v K B (by bk) h509 h510
  have h513 : EA C N K K C v := «lemma:equalanglestransitive» C N K K N C K C v (by bk) h476
  have h514 : EA C N K K C B := «lemma:equalanglestransitive» C N K K C v K C B h513 h511
  have h516 : EA B K n C N B := «lemma:angleaddition» K C B K C B B K n C N K C N K C N B h507 (by bk) (by bk) h497
  have h518 : EA C N B D F E := «lemma:equalanglestransitive» C N B B K n D F E (by bk) h163
  have h520 : RA N C L := «lemma:ray4» N L C (Or.inr (Or.inr (h363))) (by bk)
  have h523 : RA N B M := «lemma:ray4» N M B (Or.inr (Or.inr ((show BE N B M by bk)))) (by bk)
  have h524 : NC C N B := «lemma:equalanglesNC» B K n C N B h516
  have h526 : EA C N B L N M := «lemma:equalangleshelper» C N B C N B L M (by bk) h520 h523
  have h528 : EA L N M D F E := «lemma:equalanglestransitive» L N M C N B D F E (by bk) h518
  have h530 : NC L M N := «lemma:equalanglesNC» D E F L M N (by bk)
  have h532 : TR N M L := (show NC N M L by bk)
  obtain ⟨b, h533⟩ := «lemma:extension» M L M L (by bk) (by bk)
  have h535 : AS L N M N M L N L b := «proposition:32» N M L b h532 (by bk)
  obtain ⟨d, h536⟩ := «lemma:extension» E D E D h94 h94
  have h539 : TR F E D := (show NC F E D by bk)
  have h540 : AS D F E F E D F D d := «proposition:32» F E D d h539 (by bk)
  have h544 : EA D E F N M L := «lemma:equalanglestransitive» D E F L M N N M L (by bk) (by bk)
  have h545 : EA F E D N M L := «lemma:equalanglestransitive» F E D D E F N M L (by bk) h544
  have h546 : EA F D d N L b := «lemma:angleaddition» D F E F E D F D d L N M N M L N L b h540 (by bk) h545 h535
  have h547 : CO E D d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E D d by bk)))))
  have h548 : CO E D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h552 : NC d D F := «lemma:NChelper» E D F d D (by bk) h547 h548 (by bk)
  have h554 : EA d D F N L b := «lemma:equalanglestransitive» d D F F D d N L b (by bk) h546
  have h555 : CO M L b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M L b by bk)))))
  have h557 : CO M L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
  have h561 : NC b L N := «lemma:NChelper» M L N b L (by bk) h555 h557 (by bk)
  have h564 : EA d D F b L N := «lemma:equalanglestransitive» d D F N L b b L N h554 (by bk)
  have h566 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl (show F = F by bk))) h9
  have h568 : SU d D F F E := ⟨h566, (show BE d D E by bk)⟩
  have h572 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl (show N = N by bk))) (by bk)
  have h574 : SU b L N N M := ⟨h572, (show BE b L M by bk)⟩
  have h575 : EA F D E N L M := «lemma:supplements» d D F b L N F E N M h564 h568 h574
  have h579 : EA M L N F D E := «lemma:equalanglestransitive» M L N N L M F D E (by bk) (by bk)
  have h582 : EA M L N E D F := «lemma:equalanglestransitive» M L N F D E E D F h579 (by bk)
  exact ⟨A, C, L, M, N, (show (ON A J) ∧ (ON C J) ∧ (TA L M J A) ∧ (TA M N J B) ∧ (TA N L J C) ∧ (BE L A M) ∧ (BE M B N) ∧ (BE N C L) ∧ (EA L M N D E F) ∧ (EA L N M D F E) ∧ (EA M L N E D F) by bk)⟩

end Euclid
