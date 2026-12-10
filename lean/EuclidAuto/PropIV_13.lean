import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_III_16C
import EuclidAuto.L_IV_12A
import EuclidAuto.L_IV_13A
import EuclidAuto.L_NChelper
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop08
import EuclidAuto.Prop10
import EuclidAuto.Prop26B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.13» (A B C D E : 𝕄) (h1 : EE A B B C) (h2 : EE B C C D) (h3 : EE C D D E) (h4 : EE D E E A) (h5 : EA E A B A B C) (h6 : EA A B C B C D) (h7 : EA B C D C D E) (h8 : EA C D E D E A) (h9 : SS A D B C) (h10 : SS E B D C) :
    ∃ J X U V W Y Z, (CI J X X U) ∧ (TA A B J U) ∧ (TA B C J V) ∧ (TA C D J W) ∧ (TA D E J Y) ∧ (TA E A J Z) ∧ (BE A U B) ∧ (BE B V C) ∧ (BE C W D) ∧ (BE D Y E) ∧ (BE E Z A) := by
  obtain ⟨X, h11⟩ := «lemma:IV.13A» A B C D E h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h17 : NE X A := «axiom:nocollapse» X B X A (by bk) (by bk)
  obtain ⟨K, h18⟩ := «postulate:Euclid3» X A h17
  have h20 : ON A K := ⟨X, A, X, h18, (show EE X A X A by bk), h17⟩
  have h21 : ON B K := ⟨X, A, X, h18, (show EE X B X A by bk), h17⟩
  have h23 : EE X C X A := «lemma:congruencetransitive» X C X B X A (by bk) (by bk)
  have h24 : ON C K := ⟨X, A, X, h18, h23, h17⟩
  have h26 : EE X D X A := «lemma:congruencetransitive» X D X B X A (by bk) (by bk)
  have h27 : ON D K := ⟨X, A, X, h18, h26, h17⟩
  have h29 : EE X E X A := «lemma:congruencetransitive» X E X B X A (by bk) (by bk)
  have h30 : ON E K := ⟨X, A, X, h18, h29, h17⟩
  have h31 : NC A B C := «lemma:equalanglesNC» E A B A B C h5
  have h32 : NC B C D := «lemma:equalanglesNC» A B C B C D h6
  have h33 : NC C D E := «lemma:equalanglesNC» B C D C D E h7
  have h34 : NC D E A := «lemma:equalanglesNC» C D E D E A h8
  have h36 : NC E A B := «lemma:equalanglesNC» A B C E A B (by bk)
  have h38 : EE A B C D := «lemma:congruencetransitive» A B B C C D h1 h2
  have h40 : EE A B D E := «lemma:congruencetransitive» A B C D D E h38 h3
  have h42 : EE A B E A := «lemma:congruencetransitive» A B D E E A h40 h4
  have h45 : EE X C X D := «lemma:congruencetransitive» X C X B X D (by bk) (by bk)
  have h46 : EE X D X E := «lemma:congruencetransitive» X D X B X E (by bk) (by bk)
  have h47 : EE X E X A := «lemma:congruencetransitive» X E X A X A h29 (by bk)
  have h51 : (OS A X B C) ∧ (NC A X B) := «lemma:IV.12A» K X X A A B C h18 h20 h21 h24 (by bk) (by bk)
  have h57 : (OS B X C D) ∧ (NC B X C) := «lemma:IV.12A» K X X A B C D h18 h21 h24 h27 (by bk) (by bk)
  have h63 : (OS C X D E) ∧ (NC C X D) := «lemma:IV.12A» K X X A C D E h18 h24 h27 h30 (by bk) (by bk)
  have h69 : (OS D X E A) ∧ (NC D X E) := «lemma:IV.12A» K X X A D E A h18 h27 h30 h20 (by bk) (by bk)
  have h74 : (OS E X A B) ∧ (NC E X A) := «lemma:IV.12A» K X X A E A B h18 h30 h20 h21 (by bk) (by bk)
  obtain ⟨U, h77⟩ := «proposition:10» A B (by bk)
  have h82 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h83 : CO A U B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A U B by bk)))))
  have h86 : NC A U X := «lemma:NChelper» A B X A U (by bk) h82 (by bk) (by bk)
  have h91 : RR A U X := ⟨B, (show BE A U B by bk), (show EE A U B U by bk), (show EE A X B X by bk), (show NE U X by bk)⟩
  obtain ⟨V, h93⟩ := «proposition:10» B C (by bk)
  have h98 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h99 : CO B V C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B V C by bk)))))
  have h102 : NC B V X := «lemma:NChelper» B C X B V (by bk) h98 (by bk) (by bk)
  have h107 : RR B V X := ⟨C, (show BE B V C by bk), (show EE B V C V by bk), (show EE B X C X by bk), (show NE V X by bk)⟩
  obtain ⟨W, h109⟩ := «proposition:10» C D (by bk)
  have h114 : CO C D C := Or.inr (Or.inl (show C = C by bk))
  have h115 : CO C W D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C W D by bk)))))
  have h118 : NC C W X := «lemma:NChelper» C D X C W (by bk) h114 (by bk) (by bk)
  have h123 : RR C W X := ⟨D, (show BE C W D by bk), (show EE C W D W by bk), (show EE C X D X by bk), (show NE W X by bk)⟩
  obtain ⟨Y, h125⟩ := «proposition:10» D E (by bk)
  have h130 : CO D E D := Or.inr (Or.inl (show D = D by bk))
  have h131 : CO D Y E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D Y E by bk)))))
  have h134 : NC D Y X := «lemma:NChelper» D E X D Y (by bk) h130 (by bk) (by bk)
  have h139 : RR D Y X := ⟨E, (show BE D Y E by bk), (show EE D Y E Y by bk), (show EE D X E X by bk), (show NE Y X by bk)⟩
  obtain ⟨Z, h141⟩ := «proposition:10» E A (by bk)
  have h146 : CO E A E := Or.inr (Or.inl (show E = E by bk))
  have h147 : CO E Z A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E Z A by bk)))))
  have h150 : NC E Z X := «lemma:NChelper» E A X E Z (by bk) h146 (by bk) (by bk)
  have h155 : RR E Z X := ⟨A, (show BE E Z A by bk), (show EE E Z A Z by bk), (show EE E X A X by bk), (show NE Z X by bk)⟩
  have h157 : TR X A B := (show NC X A B by bk)
  have h158 : NC A U X := «lemma:rightangleNC» A U X h91
  have h160 : TR X A U := (show NC X A U by bk)
  have h164 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h166 : RA A B U := «lemma:ray4» A U B (Or.inl (show BE A U B by bk)) (by bk)
  have h168 : TR X B C := (show NC X B C by bk)
  have h172 : (EA B X C A X B) ∧ (EA C B X B A X) ∧ (EA X C B X B A) := «proposition:08» X B C X A B h168 h157 (by bk) (by bk) (by bk)
  have h176 : EA X B C B A X := «lemma:equalanglestransitive» X B C C B X B A X (by bk) (by bk)
  have h179 : EA X B C X A B := «lemma:equalanglestransitive» X B C B A X X A B h176 (by bk)
  have h180 : EA X B C X A U := «lemma:equalangleshelper» X B C X A B X U h179 h164 h166
  have h184 : RA B X X := «lemma:ray4» B X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h186 : RA B C V := «lemma:ray4» B V C (Or.inl (show BE B V C by bk)) (by bk)
  have h187 : EA X A U X B V := «lemma:equalangleshelper» X A U X B C X V (by bk) h184 h186
  have h189 : NC B V X := «lemma:rightangleNC» B V X h107
  have h191 : TR X B V := (show NC X B V by bk)
  have h192 : EA B V X A U X := «lemma:Euclid4» B V X A U X h107 h91
  have h193 : (EE B V A U) ∧ (EE X V X U) ∧ (EA B X V A X U) := «proposition:26B» X B V X A U h191 h160 (by bk) h192 (by bk)
  have h196 : TR X C D := (show NC X C D by bk)
  have h200 : (EA C X D A X B) ∧ (EA D C X B A X) ∧ (EA X D C X B A) := «proposition:08» X C D X A B h196 h157 (by bk) (by bk) (by bk)
  have h204 : EA X C D B A X := «lemma:equalanglestransitive» X C D D C X B A X (by bk) (by bk)
  have h207 : EA X C D X A B := «lemma:equalanglestransitive» X C D B A X X A B h204 (by bk)
  have h208 : EA X C D X A U := «lemma:equalangleshelper» X C D X A B X U h207 h164 h166
  have h212 : RA C X X := «lemma:ray4» C X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h214 : RA C D W := «lemma:ray4» C W D (Or.inl (show BE C W D by bk)) (by bk)
  have h215 : EA X A U X C W := «lemma:equalangleshelper» X A U X C D X W (by bk) h212 h214
  have h217 : NC C W X := «lemma:rightangleNC» C W X h123
  have h219 : TR X C W := (show NC X C W by bk)
  have h220 : EA C W X A U X := «lemma:Euclid4» C W X A U X h123 h91
  have h221 : (EE C W A U) ∧ (EE X W X U) ∧ (EA C X W A X U) := «proposition:26B» X C W X A U h219 h160 (by bk) h220 (by bk)
  have h224 : TR X D E := (show NC X D E by bk)
  have h228 : (EA D X E A X B) ∧ (EA E D X B A X) ∧ (EA X E D X B A) := «proposition:08» X D E X A B h224 h157 (by bk) (by bk) (by bk)
  have h232 : EA X D E B A X := «lemma:equalanglestransitive» X D E E D X B A X (by bk) (by bk)
  have h235 : EA X D E X A B := «lemma:equalanglestransitive» X D E B A X X A B h232 (by bk)
  have h236 : EA X D E X A U := «lemma:equalangleshelper» X D E X A B X U h235 h164 h166
  have h240 : RA D X X := «lemma:ray4» D X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h242 : RA D E Y := «lemma:ray4» D Y E (Or.inl (show BE D Y E by bk)) (by bk)
  have h243 : EA X A U X D Y := «lemma:equalangleshelper» X A U X D E X Y (by bk) h240 h242
  have h245 : NC D Y X := «lemma:rightangleNC» D Y X h139
  have h247 : TR X D Y := (show NC X D Y by bk)
  have h248 : EA D Y X A U X := «lemma:Euclid4» D Y X A U X h139 h91
  have h249 : (EE D Y A U) ∧ (EE X Y X U) ∧ (EA D X Y A X U) := «proposition:26B» X D Y X A U h247 h160 (by bk) h248 (by bk)
  have h252 : TR X E A := (show NC X E A by bk)
  have h256 : (EA E X A A X B) ∧ (EA A E X B A X) ∧ (EA X A E X B A) := «proposition:08» X E A X A B h252 h157 (by bk) (by bk) (by bk)
  have h260 : EA X E A B A X := «lemma:equalanglestransitive» X E A A E X B A X (by bk) (by bk)
  have h263 : EA X E A X A B := «lemma:equalanglestransitive» X E A B A X X A B h260 (by bk)
  have h264 : EA X E A X A U := «lemma:equalangleshelper» X E A X A B X U h263 h164 h166
  have h268 : RA E X X := «lemma:ray4» E X X (Or.inr (Or.inl (show X = X by bk))) (by bk)
  have h270 : RA E A Z := «lemma:ray4» E Z A (Or.inl (show BE E Z A by bk)) (by bk)
  have h271 : EA X A U X E Z := «lemma:equalangleshelper» X A U X E A X Z (by bk) h268 h270
  have h273 : NC E Z X := «lemma:rightangleNC» E Z X h155
  have h275 : TR X E Z := (show NC X E Z by bk)
  have h276 : EA E Z X A U X := «lemma:Euclid4» E Z X A U X h155 h91
  have h277 : (EE E Z A U) ∧ (EE X Z X U) ∧ (EA E X Z A X U) := «proposition:26B» X E Z X A U h275 h160 (by bk) h276 (by bk)
  obtain ⟨J, h280⟩ := «postulate:Euclid3» X U (by bk)
  have h282 : ON U J := ⟨X, U, X, h280, (show EE X U X U by bk), (show NE X U by bk)⟩
  have h283 : TA A B J U := «lemma:III.16C» J X X U U A B h280 h282 (by bk) h91
  have h284 : ON V J := ⟨X, U, X, h280, (show EE X V X U by bk), (show NE X U by bk)⟩
  have h285 : TA B C J V := «lemma:III.16C» J X X U V B C h280 h284 (by bk) h107
  have h286 : ON W J := ⟨X, U, X, h280, (show EE X W X U by bk), (show NE X U by bk)⟩
  have h287 : TA C D J W := «lemma:III.16C» J X X U W C D h280 h286 (by bk) h123
  have h288 : ON Y J := ⟨X, U, X, h280, (show EE X Y X U by bk), (show NE X U by bk)⟩
  have h289 : TA D E J Y := «lemma:III.16C» J X X U Y D E h280 h288 (by bk) h139
  have h290 : ON Z J := ⟨X, U, X, h280, (show EE X Z X U by bk), (show NE X U by bk)⟩
  have h291 : TA E A J Z := «lemma:III.16C» J X X U Z E A h280 h290 (by bk) h155
  exact ⟨J, X, U, V, W, Y, Z, (show (CI J X X U) ∧ (TA A B J U) ∧ (TA B C J V) ∧ (TA C D J W) ∧ (TA D E J Y) ∧ (TA E A J Z) ∧ (BE A U B) ∧ (BE B V C) ∧ (BE C W D) ∧ (BE D Y E) ∧ (BE E Z A) by bk)⟩

end Euclid
