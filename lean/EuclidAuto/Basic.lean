/-  Signature, definitions and axioms of the formal Euclid, generated from Axioms.php
    by LeanExport.py.  One sort 𝕄: points, and circles too (a circle is an object J
    with CI J C A B, "J is the circle with center C and radius AB").  -/

set_option linter.unusedSectionVars false

class EuclidSig (𝕄 : Type) where
  BE : 𝕄 → 𝕄 → 𝕄 → Prop
  EE : 𝕄 → 𝕄 → 𝕄 → 𝕄 → Prop
  CI : 𝕄 → 𝕄 → 𝕄 → 𝕄 → Prop
  ET : 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → Prop
  EF : 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → 𝕄 → Prop

export EuclidSig (BE EE CI ET EF)

namespace Euclid

variable {𝕄 : Type} [EuclidSig 𝕄]

/-- A and B are distinct points -/
abbrev NE (A B : 𝕄) : Prop := ¬(A = B)
/-- A, B, and C are collinear -/
abbrev CO (A B C : 𝕄) : Prop := (A = B) ∨ (A = C) ∨ (B = C) ∨ (BE B A C) ∨ (BE A B C) ∨ (BE A C B)
/-- A, B, and C are not collinear -/
abbrev NC (A B C : 𝕄) : Prop := (NE A B) ∧ (NE A C) ∧ (NE B C) ∧ (¬(BE A B C)) ∧ (¬(BE A C B)) ∧ (¬(BE B A C))
/-- P is outside (some) circle J of center U and radius VW -/
abbrev OC (P J : 𝕄) : Prop := ∃ X U V W, (CI J U V W) ∧ (BE U X P) ∧ (EE U X V W)
/-- B is on (some) circle J of center U and radius XY -/
abbrev ON (B J : 𝕄) : Prop := ∃ X Y U, (CI J U X Y) ∧ (EE U B X Y) ∧ (NE X Y)
/-- ABC is equilateral -/
abbrev EL (A B C : 𝕄) : Prop := (EE A B B C) ∧ (EE B C C A)
/-- ABC is a triangle -/
abbrev TR (A B C : 𝕄) : Prop := NC A B C
/-- C lies on ray AB -/
abbrev RA (A B C : 𝕄) : Prop := ∃ X, (BE X A C) ∧ (BE X A B)
/-- AB is less than CD -/
abbrev LT (A B C D : 𝕄) : Prop := ∃ X, (BE C X D) ∧ (EE C X A B)
/-- P is inside (some) circle J of center C and radius AB -/
abbrev IC (P J : 𝕄) : Prop := ∃ U V W, (CI J U V W) ∧ ((P = U) ∨ (LT U P V W))
/-- B is the midpoint of AC -/
abbrev MI (A B C : 𝕄) : Prop := (BE A B C) ∧ (EE A B B C)
/-- Angle ABC is equal to angle abc -/
abbrev EA (A B C a b c : 𝕄) : Prop := ∃ U V u v, (RA B A U) ∧ (RA B C V) ∧ (RA b a u) ∧ (RA b c v) ∧ (EE B U b u) ∧ (EE B V b v) ∧ (EE U V u v) ∧ (NC A B C)
/-- DBF is a supplement of ABC -/
abbrev SU (A B C D F : 𝕄) : Prop := (RA B C D) ∧ (BE A B F)
/-- ABC is a right angle -/
abbrev RR (A B C : 𝕄) : Prop := ∃ X, (BE A B X) ∧ (EE A B X B) ∧ (EE A C X C) ∧ (NE B C)
/-- PQ is perpendicular to AB at C and NCABP -/
abbrev PA (P Q A B C : 𝕄) : Prop := ∃ X, (CO P Q C) ∧ (CO A B C) ∧ (CO A B X) ∧ (RR X C P)
/-- PQ is perpendicular to AB -/
abbrev PE (P Q A B : 𝕄) : Prop := ∃ X, PA P Q A B X
/-- P is in the interior of angle ABC -/
abbrev IA (A B C P : 𝕄) : Prop := ∃ X Y, (RA B A X) ∧ (RA B C Y) ∧ (BE X P Y)
/-- P and Q are on opposite sides of AB -/
abbrev OS (P A B Q : 𝕄) : Prop := ∃ X, (BE P X Q) ∧ (CO A B X) ∧ (NC A B P)
/-- P and Q are on the same side of AB -/
abbrev SS (P Q A B : 𝕄) : Prop := ∃ X U V, (CO A B U) ∧ (CO A B V) ∧ (BE P U X) ∧ (BE Q V X) ∧ (NC A B P) ∧ (NC A B Q)
/-- ABC is isosceles with base BC -/
abbrev IS (A B C : 𝕄) : Prop := (TR A B C) ∧ (EE A B A C)
/-- AB cuts CD in E -/
abbrev CU (A B C D E : 𝕄) : Prop := (BE A E B) ∧ (BE C E D) ∧ (NC A B C) ∧ (NC A B D)
/-- Triangle ABC is congruent to abc -/
abbrev TC (A B C a b c : 𝕄) : Prop := (EE A B a b) ∧ (EE B C b c) ∧ (EE A C a c) ∧ (TR A B C)
/-- Angle ABC is less than angle DEF -/
abbrev AO (A B C D E F : 𝕄) : Prop := ∃ U X V, (BE U X V) ∧ (RA E D U) ∧ (RA E F V) ∧ (EA A B C D E X)
/-- AB and CD are together greater than EF -/
abbrev TG (A B C D E F : 𝕄) : Prop := ∃ X, (BE A B X) ∧ (EE B X C D) ∧ (LT E F A X)
/-- AB,CD are together greater than EF, GH -/
abbrev TT (A B C D E F G H : 𝕄) : Prop := ∃ X, (BE E F X) ∧ (EE F X G H) ∧ (TG A B C D E X)
/-- ABC and DEF make together two right angles -/
abbrev RT (A B C D E F : 𝕄) : Prop := ∃ X Y Z U V, (SU X Y U V Z) ∧ (EA A B C X Y U) ∧ (EA D E F V Y Z)
/-- AB meets CD -/
abbrev ME (A B C D : 𝕄) : Prop := ∃ X, (NE A B) ∧ (NE C D) ∧ (CO A B X) ∧ (CO C D X)
/-- AB crosses CD -/
abbrev CR (A B C D : 𝕄) : Prop := ∃ X, (BE A X B) ∧ (BE C X D)
/-- AB and CD are Tarski parallel -/
abbrev TP (A B C D : 𝕄) : Prop := (NE A B) ∧ (NE C D) ∧ (¬(ME A B C D)) ∧ (SS C D A B)
/-- AB and CD are parallel -/
abbrev PR (A B C D : 𝕄) : Prop := ∃ U V u v X, (NE A B) ∧ (NE C D) ∧ (CO A B U) ∧ (CO A B V) ∧ (NE U V) ∧ (CO C D u) ∧ (CO C D v) ∧ (NE u v) ∧ (¬(ME A B C D)) ∧ (BE U X v) ∧ (BE u X V)
/-- ABC and DEF are together equal to PQR -/
abbrev AS (A B C D E F P Q R : 𝕄) : Prop := ∃ X, (EA A B C P Q X) ∧ (EA D E F X Q R) ∧ (BE P X R)
/-- ABCD is a parallelogram -/
abbrev PG (A B C D : 𝕄) : Prop := (PR A B C D) ∧ (PR A D B C)
/-- ABCD is a square -/
abbrev SQ (A B C D : 𝕄) : Prop := (EE A B C D) ∧ (EE A B B C) ∧ (EE A B D A) ∧ (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A)
/-- ABCD is a rectangle -/
abbrev RE (A B C D : 𝕄) : Prop := (RR D A B) ∧ (RR A B C) ∧ (RR B C D) ∧ (RR C D A) ∧ (CR A C B D)
/-- AB cuts circle J at E -/
abbrev CA (A B J E : 𝕄) : Prop := ∃ C P Q, (CI J C P Q) ∧ (ON E J) ∧ (BE A E B) ∧ (IC A J) ∧ (OC B J)
/-- AB (produced) cuts circle J -/
abbrev LC (A B J : 𝕄) : Prop := ∃ C P Q X Y Z, (CI J C P Q) ∧ (CO A B X) ∧ (CO A B Y) ∧ (CO A B Z) ∧ (CA X Y J Z)
/-- angle ABC is double angle PQR -/
abbrev DA (A B C P Q R : 𝕄) : Prop := ∃ X, (EA A B X X B C) ∧ (BE A X C) ∧ (EA A B X P Q R)
/-- segment ABC is equal to segment DEF -/
abbrev ES (A B C D E F : 𝕄) : Prop := ∃ J U V W K u v w, (CI J U V W) ∧ (ON A J) ∧ (ON B J) ∧ (ON C J) ∧ (CI K u v w) ∧ (ON D K) ∧ (ON E K) ∧ (ON F K) ∧ (EE V W v w) ∧ (EE A C D F) ∧ (EA A B C D E F)
/-- line AB touches circle J at E -/
abbrev TA (A B J E : 𝕄) : Prop := ∃ C P Q X, (CI J C P Q) ∧ (ON E J) ∧ (BE A E X) ∧ (¬(LC A X J)) ∧ (CO A B X) ∧ (NE A B)
/-- ABCD and abcd are congruent rectangles -/
abbrev RC (A B C D a b c d : 𝕄) : Prop := (RE A B C D) ∧ (RE a b c d) ∧ (EE A B a b) ∧ (EE B C b c)
/-- ABCD and abcd are equal rectangles -/
abbrev ER (A B C D a b c d : 𝕄) : Prop := ∃ X Y Z U x z u w W, (RC A B C D X Y Z U) ∧ (RC a b c d x Y z u) ∧ (BE x Y Z) ∧ (BE X Y z) ∧ (BE W U w)
/-- ABCD is a base rectangle of triangle BCE -/
abbrev BR (A B C D E : 𝕄) : Prop := (RE B C D E) ∧ (CO D E A)
/-- EFGH is a figure rectangle of quadrilateral ABCD -/
abbrev FR (A B C D E F G H : 𝕄) : Prop := (RE E F G H) ∧ (BE E B F) ∧ (BE H D G) ∧ (BR C B D G F) ∧ (BR A B D H E)
/-- ABC and abc are equal triangles -/
abbrev TE (A B C a b c : 𝕄) : Prop := ∃ X Y x y, (RE A B X Y) ∧ (RE a b x y) ∧ (CO X Y C) ∧ (CO x y c) ∧ (ER A B X Y a b x y)
/-- ABCD and abcd are equal quadrilaterals -/
abbrev FE (A B C D a b c d : 𝕄) : Prop := ∃ X Y Z U x y z u, (OS A B C D) ∧ (OS a b c d) ∧ (FR A B C D X Y Z U) ∧ (FR a b c d x y z u) ∧ (ER X Y Z U x y z u)
/-- triangle ABC is equal to quadrilateral abcd -/
abbrev TF (A B C a b c d : 𝕄) : Prop := ∃ X Y x y z u, (BR A B C X Y) ∧ (FR a b c d x y z u) ∧ (ER B C X Y x y z u)
/-- circle J cuts circle K -/
abbrev CC (J K : 𝕄) : Prop := ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (IC X K) ∧ (OC Y K)
/-- circles J and K touch at A -/
abbrev CT (J K A : 𝕄) : Prop := (ON A J) ∧ (ON A K) ∧ (¬(CC J K)) ∧ (¬(CC K J))
/-- circle J touches circle K internally at A -/
abbrev TI (J K A : 𝕄) : Prop := ∃ X, (CT J K A) ∧ (ON X J) ∧ (IC X K)
/-- circles J and K touch externally at A -/
abbrev TX (J K A : 𝕄) : Prop := ∃ U V W u v w, (CT J K A) ∧ (CI J U V W) ∧ (CI K u v w) ∧ (OC U K) ∧ (OC u J)
/-- AB is nearer to E than CD is -/
abbrev CL (A B C D E : 𝕄) : Prop := ∃ X Y, (PA E X A B X) ∧ (PA E Y C D Y) ∧ (LT E X E Y)
/-- angle ABC is less than a right angle -/
abbrev AC (A B C : 𝕄) : Prop := ∃ X Y Z, (RR X Y Z) ∧ (AO A B C X Y Z)
/-- ABCD together with abcd is equal to PQRS -/
abbrev TW (A B C D a b c d P Q R S : 𝕄) : Prop := ∃ K L M N H G, (PG K L M N) ∧ (BE K H L) ∧ (BE N G M) ∧ (PG K H G N) ∧ (PG H L M G) ∧ (EF K H G N A B C D) ∧ (EF H L M G a b c d) ∧ (EF K L M N P Q R S)

end Euclid

open Euclid in
class Euclid (𝕄 : Type) [EuclidSig 𝕄] : Prop where
  «cn:congruencetransitive» : ∀ (P Q B C D E : 𝕄), (EE P Q B C) → (EE P Q D E) → EE B C D E
  «cn:congruencereflexive» : ∀ (A B : 𝕄), EE A B A B
  «cn:equalityreverse» : ∀ (A B : 𝕄), EE A B B A
  «cn:sumofparts» : ∀ (A B a b C c : 𝕄), (EE A B a b) → (EE B C b c) → (BE A B C) → (BE a b c) → EE A C a c
  «axiom:betweennessidentity» : ∀ (A B : 𝕄), ¬(BE A B A)
  «axiom:betweennesssymmetry» : ∀ (A B C : 𝕄), (BE A B C) → BE C B A
  «axiom:innertransitivity» : ∀ (A B D C : 𝕄), (BE A B D) → (BE B C D) → BE A B C
  «axiom:connectivity» : ∀ (A B D C : 𝕄), (BE A B D) → (BE A C D) → (¬(BE A B C)) → (¬(BE A C B)) → B = C
  «axiom:nocollapse» : ∀ (A B C D : 𝕄), (NE A B) → (EE A B C D) → NE C D
  «axiom:5-line» : ∀ (B C b c A D a d : 𝕄), (EE B C b c) → (EE A D a d) → (EE B D b d) → (BE A B C) → (BE a b c) → (EE A B a b) → EE D C d c
  «postulate:Pasch-inner» : ∀ (A P C B Q : 𝕄), (BE A P C) → (BE B Q C) → (NC A C B) → ∃ X, (BE A X Q) ∧ (BE B X P)
  «postulate:Pasch-outer» : ∀ (A P C B Q : 𝕄), (BE A P C) → (BE B C Q) → (NC B Q A) → ∃ X, (BE A X Q) ∧ (BE B P X)
  «postulate:Euclid2» : ∀ (A B : 𝕄), (NE A B) → ∃ X, BE A B X
  «postulate:Euclid3» : ∀ (A B : 𝕄), (NE A B) → ∃ X, CI X A A B
  «postulate:line-circle» : ∀ (K C P Q B A : 𝕄), (CI K C P Q) → (IC B K) → (NE A B) → ∃ X Y, (CO A B X) ∧ (BE A B Y) ∧ (ON X K) ∧ (ON Y K) ∧ (BE X B Y)
  «postulate:circle-circle» : ∀ (J C R S P Q K D F G : 𝕄), (CI J C R S) → (IC P J) → (OC Q J) → (CI K D F G) → (ON P K) → (ON Q K) → ∃ X, (ON X J) ∧ (ON X K)
  «postulate:Euclid5» : ∀ (r t s p q a : 𝕄), (BE r t s) → (BE p t q) → (BE r a q) → (EE p t q t) → (EE t r t s) → (NC p q s) → ∃ X, (BE p a X) ∧ (BE s q X)
  «postulate:cyclicquad» : ∀ (F A B C D : 𝕄), (EE F A F B) → (EE F A F C) → (EE F A F D) → (NE A B) → (NE A C) → (NE A D) → (NE B C) → (NE B D) → (NE C D) → (NE F A) → (¬(CR A D B C)) → (¬(CR A B C D)) → CR A C B D
  «axiom:circle-center-radius» : ∀ (J A B C P : 𝕄), (CI J A B C) → (ON P J) → EE A P B C
  «axiom:congruentequal» : ∀ (A B C a b c : 𝕄), (TC A B C a b c) → ET A B C a b c
  «axiom:ETpermutation» : ∀ (A B C a b c : 𝕄), (ET A B C a b c) → (ET A B C b c a) ∧ (ET A B C a c b) ∧ (ET A B C b a c) ∧ (ET A B C c b a) ∧ (ET A B C c a b)
  «axiom:ETsymmetric» : ∀ (A B C a b c : 𝕄), (ET A B C a b c) → ET a b c A B C
  «axiom:EFpermutation» : ∀ (A B C D a b c d : 𝕄), (EF A B C D a b c d) → (EF A B C D b c d a) ∧ (EF A B C D d c b a) ∧ (EF A B C D c d a b) ∧ (EF A B C D b a d c) ∧ (EF A B C D d a b c) ∧ (EF A B C D c b a d) ∧ (EF A B C D a d c b)
  «axiom:halvesofequals» : ∀ (A B C D a b c d : 𝕄), (ET A B C B C D) → (OS A B C D) → (ET a b c b c d) → (OS a b c d) → (EF A B D C a b d c) → ET A B C a b c
  «axiom:EFsymmetric» : ∀ (A B C D a b c d : 𝕄), (EF A B C D a b c d) → EF a b c d A B C D
  «axiom:EFtransitive» : ∀ (A B C D a b c d P Q R S : 𝕄), (EF A B C D a b c d) → (EF a b c d P Q R S) → EF A B C D P Q R S
  «axiom:ETtransitive» : ∀ (A B C a b c P Q R : 𝕄), (ET A B C a b c) → (ET a b c P Q R) → ET A B C P Q R
  «axiom:cutoff1» : ∀ (A B C a b c E D e d : 𝕄), (BE A B C) → (BE a b c) → (BE E D C) → (BE e d c) → (ET B C D b c d) → (ET A C E a c e) → EF A B D E a b d e
  «axiom:cutoff2» : ∀ (B C D b c d E e A a : 𝕄), (BE B C D) → (BE b c d) → (ET C D E c d e) → (EF A B D E a b d e) → EF A B C E a b c e
  «axiom:paste1» : ∀ (A B C a b c E D e d : 𝕄), (BE A B C) → (BE a b c) → (BE E D C) → (BE e d c) → (ET B C D b c d) → (EF A B D E a b d e) → ET A C E a c e
  «axiom:deZolt1» : ∀ (B E D C : 𝕄), (BE B E D) → ¬(ET D B C E B C)
  «axiom:deZolt2» : ∀ (A B C E F : 𝕄), (TR A B C) → (BE B E A) → (BE B F C) → ¬(ET A B C E B F)
  «axiom:paste2» : ∀ (B C D b c d E e A a M m : 𝕄), (BE B C D) → (BE b c d) → (ET C D E c d e) → (EF A B C E a b c e) → (BE A M D) → (BE B M E) → (BE a m d) → (BE b m e) → EF A B D E a b d e
  «axiom:paste3» : ∀ (A B C a b c D d M m : 𝕄), (ET A B C a b c) → (ET A B D a b d) → (BE C M D) → ((BE A M B) ∨ (A = M) ∨ (M = B)) → (BE c m d) → ((BE a m b) ∨ (a = m) ∨ (m = b)) → EF A C B D a c b d
  «axiom:paste4» : ∀ (A B m D F K H G e C M L P J : 𝕄), (EF A B m D F K H G) → (EF D B e C G H M L) → (BE A P C) → (BE B P D) → (BE K H M) → (BE F G L) → (BE B m D) → (BE B e C) → (BE F J M) → (BE K J L) → EF A B C D F K M L

namespace Euclid

variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

-- Facts about equality, which in Lean are part of the logic
theorem «cn:equalitytransitive» (A C B : 𝕄) (h1 : A = C) (h2 : B = C) : A = B := h1.trans h2.symm
theorem «cn:equalityreflexive» (A : 𝕄) : A = A := rfl
theorem «cn:stability» (A B : 𝕄) (h : ¬NE A B) : A = B := Classical.byContradiction h

-- Collinear and noncollinear are complementary
theorem nc_of_not_co {A B C : 𝕄} (h : CO A B C → False) : NC A B C :=
  ⟨fun e => h (Or.inl e), fun e => h (Or.inr (Or.inl e)), fun e => h (Or.inr (Or.inr (Or.inl e))),
   fun b => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b))))),
   fun b => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b))))),
   fun b => h (Or.inr (Or.inr (Or.inr (Or.inl b))))⟩
theorem co_of_not_nc {A B C : 𝕄} (h : NC A B C → False) : CO A B C :=
  Classical.byContradiction fun hc => h (nc_of_not_co hc)
theorem nc_co_false {A B C : 𝕄} (hn : NC A B C) (hc : CO A B C) : False := by
  rcases hc with e | e | e | b | b | b
  · exact hn.1 e
  · exact hn.2.1 e
  · exact hn.2.2.1 e
  · exact hn.2.2.2.2.2 b
  · exact hn.2.2.2.1 b
  · exact hn.2.2.2.2.1 b

end Euclid
