import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_3_6a
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglebisectorunique
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumassociative
import EuclidAuto.L_anglesumassociative2
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_crossbar
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop09
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:sumsofdoubles» (F E B A C H : 𝕄) (h1 : DA F E B F A B) (h2 : DA F E C F A C) (h3 : AS B E F F E C B E C) (h4 : AS B A F F A C B A C) (h5 : BE A E H) (h6 : BE B H C) (h7 : BE A E F) :
    DA B E C B A C := by
  have h8 : AS F A C F A C F E C := «lemma:doublesum2» F E C F A C h2
  have h9 : NC F E C := «lemma:anglesumNC» F A C F A C F E C h8
  obtain ⟨P, h10⟩ := «proposition:09» F E C h9
  obtain ⟨X, Y, h13⟩ := (show IA F E C P by bk)
  have h18 : CO E F X := «lemma:rayimpliescollinear» E F X (by bk)
  have h20 : NE E X := «lemma:raystrict» E F X (by bk)
  have h23 : CO F E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h24 : NC X E C := «lemma:NChelper» F E C X E (by bk) (by bk) h23 (by bk)
  have h26 : CO E C Y := «lemma:rayimpliescollinear» E C Y (by bk)
  have h27 : CO E C E := Or.inr (Or.inl (show E = E by bk))
  have h28 : NE E Y := «lemma:raystrict» E C Y (by bk)
  have h30 : NC E Y X := «lemma:NChelper» E C X E Y (by bk) h27 h26 h28
  have h32 : NE E X := «lemma:raystrict» E F X (by bk)
  have h35 : RA E X X := «lemma:ray4» E X X (Or.inr (Or.inl (show X = X by bk))) h32
  have h36 : RA E Y Y := «lemma:ray4» E Y Y (Or.inr (Or.inl (show Y = Y by bk))) h28
  have h40 : EA X E Y F E C := ⟨X, Y, X, Y, h35, h36, (show RA E F X by bk), (show RA E C Y by bk), (show EE E X E X by bk), (show EE E Y E Y by bk), (show EE X Y X Y by bk), (show NC X E Y by bk)⟩
  have h42 : NC F E P := «lemma:equalanglesNC» P E C F E P (by bk)
  have h43 : NC P E C := «lemma:equalanglesNC» F E P P E C (by bk)
  have h50 : RA E P P := «lemma:ray4» E P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h51 : EA F E P X E P := ⟨X, P, X, P, (show RA E F X by bk), h50, h35, h50, (show EE E X E X by bk), (show EE E P E P by bk), (show EE X P X P by bk), h42⟩
  have h54 : RA E Y Y := «lemma:ray4» E Y Y (Or.inr (Or.inl (show Y = Y by bk))) h28
  have h57 : EA P E C P E Y := ⟨P, Y, P, Y, h50, (show RA E C Y by bk), h50, h54, (show EE E P E P by bk), (show EE E Y E Y by bk), (show EE P Y P Y by bk), h43⟩
  have h59 : AS F E P P E C X E Y := ⟨P, h51, h57, (show BE X P Y by bk)⟩
  have h61 : AS F E P P E C F E C := «lemma:angleaddition2» F E P P E C X E Y F E C h59 (by bk)
  have h63 : AS F E P F E P F E C := «lemma:anglesumrespectscongruence» F E P P E C F E C F E P F E P h61 (by bk) (by bk)
  have h64 : DA F E C F E P := «lemma:doublesum» F E P F E C h63
  have h66 : EA F E P F A C := «lemma:anglebisectorunique» F E C F E P F A C h64 (by bk)
  have h68 : AS F A B F A B F E B := «lemma:doublesum2» F E B F A B h1
  have h69 : NC F E B := «lemma:anglesumNC» F A B F A B F E B h68
  obtain ⟨Q, h70⟩ := «proposition:09» F E B h69
  obtain ⟨x, y, h73⟩ := (show IA F E B Q by bk)
  have h78 : CO E F x := «lemma:rayimpliescollinear» E F x (by bk)
  have h80 : NE E x := «lemma:raystrict» E F x (by bk)
  have h82 : NC x E B := «lemma:NChelper» F E B x E (by bk) (by bk) h23 (by bk)
  have h84 : CO E B y := «lemma:rayimpliescollinear» E B y (by bk)
  have h85 : CO E B E := Or.inr (Or.inl (show E = E by bk))
  have h86 : NE E y := «lemma:raystrict» E B y (by bk)
  have h88 : NC E y x := «lemma:NChelper» E B x E y (by bk) h85 h84 h86
  have h90 : NE E x := «lemma:raystrict» E F x (by bk)
  have h93 : RA E x x := «lemma:ray4» E x x (Or.inr (Or.inl (show x = x by bk))) h90
  have h94 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl (show y = y by bk))) h86
  have h98 : EA x E y F E B := ⟨x, y, x, y, h93, h94, (show RA E F x by bk), (show RA E B y by bk), (show EE E x E x by bk), (show EE E y E y by bk), (show EE x y x y by bk), (show NC x E y by bk)⟩
  have h100 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q (by bk)
  have h101 : NC Q E B := «lemma:equalanglesNC» F E Q Q E B (by bk)
  have h108 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h109 : EA F E Q x E Q := ⟨x, Q, x, Q, (show RA E F x by bk), h108, h93, h108, (show EE E x E x by bk), (show EE E Q E Q by bk), (show EE x Q x Q by bk), h100⟩
  have h112 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl (show y = y by bk))) h86
  have h115 : EA Q E B Q E y := ⟨Q, y, Q, y, h108, (show RA E B y by bk), h108, h112, (show EE E Q E Q by bk), (show EE E y E y by bk), (show EE Q y Q y by bk), h101⟩
  have h117 : AS F E Q Q E B x E y := ⟨Q, h109, h115, (show BE x Q y by bk)⟩
  have h119 : AS F E Q Q E B F E B := «lemma:angleaddition2» F E Q Q E B x E y F E B h117 (by bk)
  have h121 : AS F E Q F E Q F E B := «lemma:anglesumrespectscongruence» F E Q Q E B F E B F E Q F E Q h119 (by bk) (by bk)
  have h122 : DA F E B F E Q := «lemma:doublesum» F E Q F E B h121
  have h124 : EA F E Q F A B := «lemma:anglebisectorunique» F E B F E Q F A B h122 (by bk)
  have h129 : NC B A C := «lemma:anglesumNC» B A F F A C B A C h4
  have h132 : NC F E B := «lemma:anglesumNC» F E Q F E Q F E B (by bk)
  have h134 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h135 : NC F E B := «lemma:anglesumNC» F E Q F E Q F E B (by bk)
  have h138 : RA A E H := «lemma:ray4» A H E (Or.inr (Or.inr (h5))) (by bk)
  have h140 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr (h7))) (by bk)
  have h143 : RA E F H := ⟨A, (show BE A E H by bk), (show BE A E F by bk)⟩
  have h146 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h148 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h153 : EA B E F B E H := ⟨B, H, B, H, h146, h143, h146, h148, (show EE E B E B by bk), (show EE E H E H by bk), (show EE B H B H by bk), (show NC B E F by bk)⟩
  have h159 : NC F E C := «lemma:anglesumNC» F E P F E P F E C (by bk)
  have h161 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h162 : NC F E C := «lemma:anglesumNC» F E P F E P F E C (by bk)
  have h164 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h168 : EA C E F C E H := ⟨C, H, C, H, h164, h143, h164, h148, (show EE E C E C by bk), (show EE E H E H by bk), (show EE C H C H by bk), (show NC C E F by bk)⟩
  have h171 : EA F E C C E H := «lemma:equalanglestransitive» F E C C E F C E H (by bk) h168
  have h172 : NC C E H := «lemma:equalanglesNC» F E C C E H h171
  have h174 : EA F E C H E C := «lemma:equalanglestransitive» F E C C E H H E C h171 (by bk)
  have h177 : AS B E F F E C B E C := ⟨H, (show EA B E F B E H by bk), h174, h6⟩
  have h180 : RA E H F := «lemma:ray5» E F H (by bk)
  have h182 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h187 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h188 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q (by bk)
  have h190 : EA Q E F Q E H := ⟨Q, F, Q, F, h187, h182, h187, h180, (show EE E Q E Q by bk), (show EE E F E F by bk), (show EE Q F Q F by bk), (show NC Q E F by bk)⟩
  have h194 : RA E P P := «lemma:ray4» E P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h199 : NC F E P := «lemma:equalanglesNC» P E C F E P (by bk)
  have h200 : EA F E P H E P := ⟨F, P, F, P, (show RA E F F by bk), h194, (show RA E H F by bk), h194, (show EE E F E F by bk), (show EE E P E P by bk), (show EE F P F P by bk), h199⟩
  have h202 : RA E Y C := «lemma:ray5» E C Y (by bk)
  have h204 : RA E X H := «lemma:ray3» E F X H (by bk) (by bk)
  have h206 : NC F E C := «lemma:equalanglesNC» C E F F E C (by bk)
  have h209 : TR X E Y := (show NC X E Y by bk)
  obtain ⟨s, h211⟩ := «lemma:crossbar» X E Y P H C h209 (by bk) h204 h202
  have h215 : RA E y B := «lemma:ray5» E B y (by bk)
  have h217 : RA E x H := «lemma:ray3» E F x H (by bk) (by bk)
  have h218 : NC F E B := «lemma:equalanglesNC» x E y F E B (by bk)
  have h221 : TR x E y := (show NC x E y by bk)
  obtain ⟨r, h223⟩ := «lemma:crossbar» x E y Q H B h221 (by bk) h217 h215
  have h229 : BE r H C := «lemma:3.6a» B r H C (by bk) (by bk)
  have h231 : BE r H s := «axiom:innertransitivity» r H C s h229 (by bk)
  have h236 : NE E r := «lemma:raystrict» E Q r (by bk)
  have h237 : RA E r r := «lemma:ray4» E r r (Or.inr (Or.inl (show r = r by bk))) h236
  have h239 : NE E H := «lemma:raystrict» E F H (by bk)
  have h240 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl (show H = H by bk))) h239
  have h245 : EA Q E F r E H := ⟨r, H, r, H, (show RA E Q r by bk), (show RA E F H by bk), h237, h240, (show EE E r E r by bk), (show EE E H E H by bk), (show EE r H r H by bk), (show NC Q E F by bk)⟩
  have h249 : NE E s := «lemma:raystrict» E P s (by bk)
  have h250 : RA E s s := «lemma:ray4» E s s (Or.inr (Or.inl (show s = s by bk))) h249
  have h254 : EA P E F s E H := ⟨s, H, s, H, (show RA E P s by bk), (show RA E F H by bk), h250, h240, (show EE E s E s by bk), (show EE E H E H by bk), (show EE s H s H by bk), (show NC P E F by bk)⟩
  have h255 : EA F E P H E s := «lemma:equalanglesflip» P E F s E H h254
  have h256 : AS Q E F F E P r E s := ⟨H, h245, h255, h231⟩
  have h264 : NC r E s := «lemma:anglesumNC» Q E F F E P r E s h256
  have h265 : EA r E s Q E P := ⟨r, s, r, s, h237, h250, (show RA E Q r by bk), (show RA E P s by bk), (show EE E r E r by bk), (show EE E s E s by bk), (show EE r s r s by bk), h264⟩
  have h266 : AS Q E F F E P Q E P := «lemma:angleaddition2» Q E F F E P r E s Q E P h256 h265
  have h267 : AS F E P Q E F Q E P := («lemma:anglesumcommutative» Q E F F E P Q E P h266).2
  have h273 : RA E y y := «lemma:ray4» E y y (Or.inr (Or.inl (show y = y by bk))) h86
  have h275 : RA E Q Q := «lemma:ray4» E Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h280 : EA B E Q y E Q := ⟨y, Q, y, Q, (show RA E B y by bk), h275, h273, h275, (show EE E y E y by bk), (show EE E Q E Q by bk), (show EE y Q y Q by bk), (show NC B E Q by bk)⟩
  have h283 : RA E x x := «lemma:ray4» E x x (Or.inr (Or.inl (show x = x by bk))) h90
  have h285 : EA Q E F Q E x := ⟨r, H, r, H, (show RA E Q r by bk), (show RA E F H by bk), (show RA E Q r by bk), h217, (show EE E r E r by bk), (show EE E H E H by bk), (show EE r H r H by bk), (show NC Q E F by bk)⟩
  have h287 : AS B E Q Q E F y E x := ⟨Q, h280, h285, (show BE y Q x by bk)⟩
  have h288 : NC y E x := «lemma:anglesumNC» B E Q Q E F y E x h287
  have h296 : EA y E x B E F := ⟨y, x, y, x, (show RA E y y by bk), (show RA E x x by bk), (show RA E B y by bk), (show RA E F x by bk), (show EE E y E y by bk), (show EE E x E x by bk), (show EE y x y x by bk), h288⟩
  have h297 : AS B E Q Q E F B E F := «lemma:angleaddition2» B E Q Q E F y E x B E F h287 h296
  have h298 : NC B E F := «lemma:anglesumNC» B E Q Q E F B E F h297
  have h305 : EA B E F B E H := ⟨B, H, B, H, (show RA E B B by bk), (show RA E F H by bk), (show RA E B B by bk), (show RA E H H by bk), (show EE E B E B by bk), (show EE E H E H by bk), (show EE B H B H by bk), h298⟩
  have h306 : NC F E P := «lemma:equalanglesNC» P E C F E P (by bk)
  have h314 : EA F E P H E s := ⟨H, s, H, s, (show RA E F H by bk), (show RA E P s by bk), (show RA E H H by bk), (show RA E s s by bk), (show EE E H E H by bk), (show EE E s E s by bk), (show EE H s H s by bk), h306⟩
  have h317 : BE B H s := «axiom:innertransitivity» B H C s (by bk) (by bk)
  have h318 : AS B E F F E P B E s := ⟨H, h305, h314, h317⟩
  have h319 : NC B E s := «lemma:anglesumNC» B E F F E P B E s h318
  have h326 : EA B E s B E P := ⟨B, s, B, s, (show RA E B B by bk), (show RA E s s by bk), (show RA E B B by bk), (show RA E P s by bk), (show EE E B E B by bk), (show EE E s E s by bk), (show EE B s B s by bk), h319⟩
  have h327 : AS B E F F E P B E P := «lemma:angleaddition2» B E F F E P B E s B E P h318 h326
  have h329 : AS B E Q Q E P B E P := «lemma:anglesumassociative» B E Q Q E F B E F F E P B E P Q E P h297 h327 (by bk)
  have h330 : NC B E P := «lemma:anglesumNC» B E Q Q E P B E P h329
  have h331 : NC P E C := «lemma:equalanglesNC» P E C P E C (by bk)
  have h340 : EA B E P B E s := ⟨B, s, B, s, (show RA E B B by bk), (show RA E P s by bk), (show RA E B B by bk), (show RA E s s by bk), (show EE E B E B by bk), (show EE E s E s by bk), (show EE B s B s by bk), h330⟩
  have h341 : EA P E C s E C := ⟨s, C, s, C, (show RA E P s by bk), (show RA E C C by bk), (show RA E s s by bk), (show RA E C C by bk), (show EE E s E s by bk), (show EE E C E C by bk), (show EE s C s C by bk), h331⟩
  have h342 : BE B s C := «lemma:3.5b» B H C s (by bk) (by bk)
  have h343 : AS B E P P E C B E C := ⟨s, h340, h341, h342⟩
  have h344 : AS P E C B E P B E C := («lemma:anglesumcommutative» B E P P E C B E C h343).2
  have h345 : AS Q E P B E Q B E P := («lemma:anglesumcommutative» B E Q Q E P B E P h329).2
  have h348 : AS P E C B E P B E C := («lemma:anglesumcommutative» B E P P E C B E C (by bk)).2
  have h350 : NC Q E P := «lemma:anglesumNC» Q E F F E P Q E P (by bk)
  have h359 : EA Q E P r E s := ⟨r, s, r, s, (show RA E Q r by bk), (show RA E P s by bk), (show RA E r r by bk), (show RA E s s by bk), (show EE E r E r by bk), (show EE E s E s by bk), (show EE r s r s by bk), h350⟩
  have h364 : BE r s C := «lemma:3.5b» r H C s h229 (by bk)
  have h365 : AS Q E P P E C r E C := ⟨s, h359, (show EA P E C s E C by bk), h364⟩
  have h366 : NC r E C := «lemma:anglesumNC» Q E P P E C r E C h365
  have h367 : RA E r Q := «lemma:ray5» E Q r (by bk)
  have h372 : EA r E C Q E C := ⟨Q, C, Q, C, h367, (show RA E C C by bk), h275, (show RA E C C by bk), (show EE E Q E Q by bk), (show EE E C E C by bk), (show EE Q C Q C by bk), h366⟩
  have h373 : AS Q E P P E C Q E C := «lemma:angleaddition2» Q E P P E C r E C Q E C h365 h372
  have h374 : AS Q E P B E Q B E P := («lemma:anglesumcommutative» B E Q Q E P B E P (by bk)).2
  have h382 : EA F E P H E s := ⟨H, s, H, s, (show RA E F H by bk), (show RA E P s by bk), (show RA E H H by bk), (show RA E s s by bk), (show EE E H E H by bk), (show EE E s E s by bk), (show EE H s H s by bk), h306⟩
  have h383 : NC H E s := «lemma:equalanglesNC» F E P H E s h382
  have h385 : EA F E P s E H := «lemma:equalanglestransitive» F E P H E s s E H h382 (by bk)
  have h387 : EA P E C s E H := «lemma:equalanglestransitive» P E C F E P s E H (by bk) h385
  have h390 : NC F E Q := «lemma:equalanglesNC» Q E B F E Q (by bk)
  have h398 : EA F E Q H E r := ⟨H, r, H, r, (show RA E F H by bk), (show RA E Q r by bk), (show RA E H H by bk), (show RA E r r by bk), (show EE E H E H by bk), (show EE E r E r by bk), (show EE H r H r by bk), h390⟩
  have h399 : EA Q E B H E r := «lemma:equalanglestransitive» Q E B F E Q H E r (by bk) h398
  have h402 : EA B E Q H E r := «lemma:equalanglestransitive» B E Q Q E B H E r (by bk) h399
  have h405 : AS P E C B E Q s E r := ⟨H, h387, h402, (show BE s H r by bk)⟩
  have h406 : NC s E r := «lemma:anglesumNC» P E C B E Q s E r h405
  have h414 : EA s E r P E Q := ⟨s, r, s, r, (show RA E s s by bk), (show RA E r r by bk), (show RA E P s by bk), (show RA E Q r by bk), (show EE E s E s by bk), (show EE E r E r by bk), (show EE s r s r by bk), h406⟩
  have h415 : NC P E Q := «lemma:equalanglesNC» s E r P E Q h414
  have h417 : EA s E r Q E P := «lemma:equalanglestransitive» s E r P E Q Q E P h414 (by bk)
  have h418 : AS P E C B E Q Q E P := «lemma:angleaddition2» P E C B E Q s E r Q E P h405 h417
  have h419 : AS Q E P Q E P B E C := «lemma:anglesumassociative2» B E Q Q E P B E P P E C B E C Q E P Q E C (by bk) h348 h418 h373
  have h424 : EA B A F Q E F := «lemma:equalanglesflip» F A B F E Q (by bk)
  have h426 : NC F A B := «lemma:equalanglesNC» F E Q F A B h124
  have h429 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h432 : RA A F H := «lemma:ray3» A E F H (by bk) (by bk)
  have h435 : RA A H H := «lemma:ray4» A H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h439 : EA B A F B A H := ⟨B, H, B, H, h429, h432, h429, h435, (show EE A B A B by bk), (show EE A H A H by bk), (show EE B H B H by bk), (show NC B A F by bk)⟩
  have h441 : NC B A C := «lemma:anglesumNC» B A F F A C B A C h4
  have h443 : CO B C H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE B H C by bk))))))
  have h445 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h446 : NC H C A := «lemma:NChelper» B C A H C (by bk) h443 h445 (by bk)
  have h448 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h454 : EA H A C F A C := ⟨H, C, H, C, (show RA A H H by bk), h448, (show RA A F H by bk), h448, (show EE A H A H by bk), (show EE A C A C by bk), (show EE H C H C by bk), (show NC H A C by bk)⟩
  have h458 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h463 : NC F A C := «lemma:equalanglesNC» H A C F A C h454
  have h464 : EA F A C H A C := ⟨H, C, H, C, (show RA A F H by bk), (show RA A C C by bk), (show RA A H H by bk), (show RA A C C by bk), (show EE A H A H by bk), (show EE A C A C by bk), (show EE H C H C by bk), h463⟩
  have h466 : AS B A F F A C B A C := ⟨H, (show EA B A F B A H by bk), h464, (show BE B H C by bk)⟩
  have h467 : AS Q E F F E P B A C := «lemma:anglesumrespectscongruence» B A F F A C B A C Q E F F E P h466 h424 (by bk)
  have h469 : EA B A C Q E P := «lemma:angleaddition» B A F F A C B A C Q E F F E P Q E P h466 h424 (by bk) (by bk)
  have h471 : AS B A C B A C B E C := «lemma:anglesumrespectscongruence» Q E P Q E P B E C B A C B A C h419 (by bk) (by bk)
  have h472 : DA B E C B A C := «lemma:doublesum» B A C B E C h471
  exact h472

end Euclid
