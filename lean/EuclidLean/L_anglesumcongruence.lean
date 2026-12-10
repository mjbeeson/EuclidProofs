import EuclidLean.Basic
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_differenceofparts
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_fiveline
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumcongruence» (A B C D E F P Q R U V W : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA P Q R U V W) :
    AS A B C D E F U V W := by
  obtain ⟨X, h3⟩ := id h1
  have h4 : EA A B C P Q X := h3.1
  have h5 : EA D E F X Q R := h3.2.1
  have h6 : BE P X R := h3.2.2
  obtain ⟨J, M, j, m, h7⟩ := id h2
  have h8 : RA Q P J := h7.1
  have h9 : RA Q R M := h7.2.1
  have h10 : RA V U j := h7.2.2.1
  have h11 : RA V W m := h7.2.2.2.1
  have h12 : EE Q J V j := h7.2.2.2.2.1
  have h13 : EE Q M V m := h7.2.2.2.2.2.1
  have h14 : EE J M j m := h7.2.2.2.2.2.2.1
  have h15 : NC P Q R := h7.2.2.2.2.2.2.2
  have h16 : TR P Q R := h15
  obtain ⟨K, h17⟩ := «lemma:crossbar» P Q R X J M h16 h6 h8 h9
  have h18 : RA Q X K := h17.1
  have h19 : BE J K M := h17.2
  have h20 : NE J K := («lemma:betweennotequal» J K M h19).2.1
  have h21 : NE J M := («lemma:betweennotequal» J K M h19).2.2
  have h22 : NE j m := «axiom:nocollapse» J M j m h21 h14
  obtain ⟨k, h23⟩ := «lemma:layoff» j m J K h22 h20
  have h24 : RA j m k := h23.1
  have h25 : EE j k J K := h23.2
  have h26 : EE J K J K := «cn:congruencereflexive» J K
  have h27 : LT J K J M := ⟨K, h19, h26⟩
  have h28 : EE J K j k := «lemma:congruencesymmetric» j k J K h25
  have h29 : LT j k J M := «lemma:lessthancongruence2» J K J M j k h27 h28
  have h30 : LT j k j m := «lemma:lessthancongruence» j k J M j m h29 h14
  have h31 : RA j k m := «lemma:ray5» j m k h24
  have h32 : BE j k m := «lemma:lessthanbetween» j k m h30 h31
  have h33 : EE K M k m := «lemma:differenceofparts» J K j k M m h28 h14 h19 h32
  have h34 : CO J K M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
  have h35 : EE J Q j V := («lemma:congruenceflip» Q J V j h12).1
  have h36 : EE M Q m V := («lemma:congruenceflip» Q M V m h13).1
  have h37 : EE K Q k V := «lemma:fiveline» J K M j k m Q V h34 h28 h33 h35 h36 h14 h21
  have h38 : EE Q K V k := («lemma:congruenceflip» K Q k V h37).1
  have h39 : NC P Q X := «lemma:equalanglesNC» A B C P Q X h4
  have h40 : CO Q P J := «lemma:rayimpliescollinear» Q P J h8
  have h41 : CO P Q J := («lemma:collinearorder» Q P J h40).1
  have h42 : Q = Q := «cn:equalityreflexive» Q
  have h43 : CO P Q Q := Or.inr (Or.inr (Or.inl h42))
  have h44 : NE Q J := «lemma:raystrict» Q P J h8
  have h45 : NE J Q := «lemma:inequalitysymmetric» Q J h44
  have h46 : NC J Q X := «lemma:NChelper» P Q X J Q h39 h41 h43 h45
  have h47 : NC Q X J := («lemma:NCorder» J Q X h46).2.1
  have h48 : CO Q X K := «lemma:rayimpliescollinear» Q X K h18
  have h49 : CO Q X Q := Or.inr (Or.inl h42)
  have h50 : NE Q K := «lemma:raystrict» Q X K h18
  have h51 : NC Q K J := «lemma:NChelper» Q X J Q K h47 h49 h48 h50
  have h52 : NC J Q K := («lemma:NCorder» Q K J h51).2.2.1
  have h53 : J = J := «cn:equalityreflexive» J
  have h54 : RA Q J J := «lemma:ray4» Q J J (Or.inr (Or.inl h53)) h44
  have h55 : K = K := «cn:equalityreflexive» K
  have h56 : RA Q K K := «lemma:ray4» Q K K (Or.inr (Or.inl h55)) h50
  have h57 : NE V j := «lemma:raystrict» V U j h10
  have h58 : j = j := «cn:equalityreflexive» j
  have h59 : RA V j j := «lemma:ray4» V j j (Or.inr (Or.inl h58)) h57
  have h60 : NE V k := «axiom:nocollapse» Q K V k h50 h38
  have h61 : k = k := «cn:equalityreflexive» k
  have h62 : RA V k k := «lemma:ray4» V k k (Or.inr (Or.inl h61)) h60
  have h63 : EA J Q K j V k := ⟨J, K, j, k, h54, h56, h59, h62, h12, h38, h28, h52⟩
  have h64 : NC J Q R := «lemma:NChelper» P Q R J Q h15 h41 h43 h45
  have h65 : NC Q R J := («lemma:NCorder» J Q R h64).2.1
  have h66 : CO Q R M := «lemma:rayimpliescollinear» Q R M h9
  have h67 : CO Q R Q := Or.inr (Or.inl h42)
  have h68 : NE Q M := «lemma:raystrict» Q R M h9
  have h69 : NC Q M J := «lemma:NChelper» Q R J Q M h65 h67 h66 h68
  have h70 : NC J Q M := («lemma:NCorder» Q M J h69).2.2.1
  have h71 : NC J M Q := («lemma:NCorder» J Q M h70).2.2.2.1
  have h72 : CO J M K := («lemma:collinearorder» J K M h34).2.2.2.1
  have h73 : M = M := «cn:equalityreflexive» M
  have h74 : CO J M M := Or.inr (Or.inr (Or.inl h73))
  have h75 : NE K M := («lemma:betweennotequal» J K M h19).1
  have h76 : NC K M Q := «lemma:NChelper» J M Q K M h71 h72 h74 h75
  have h77 : NC Q M K := («lemma:NCorder» K M Q h76).2.2.2.2
  have h78 : NC Q K M := («lemma:NCorder» K M Q h76).2.2.1
  have h79 : NC K Q M := («lemma:NCorder» Q K M h78).1
  have h80 : RA Q M M := «lemma:ray4» Q M M (Or.inr (Or.inl h73)) h68
  have h81 : NE V m := «axiom:nocollapse» Q M V m h68 h13
  have h82 : m = m := «cn:equalityreflexive» m
  have h83 : RA V m m := «lemma:ray4» V m m (Or.inr (Or.inl h82)) h81
  have h84 : EA K Q M k V m := ⟨K, M, k, m, h56, h80, h62, h83, h38, h13, h33, h79⟩
  have h85 : NC U V W := «lemma:equalanglesNC» P Q R U V W h2
  have h86 : CO V U j := «lemma:rayimpliescollinear» V U j h10
  have h87 : CO U V j := («lemma:collinearorder» V U j h86).1
  have h88 : V = V := «cn:equalityreflexive» V
  have h89 : CO U V V := Or.inr (Or.inr (Or.inl h88))
  have h90 : NE j V := «lemma:inequalitysymmetric» V j h57
  have h91 : NC j V W := «lemma:NChelper» U V W j V h85 h87 h89 h90
  have h92 : NC V W j := («lemma:NCorder» j V W h91).2.1
  have h93 : CO V W m := «lemma:rayimpliescollinear» V W m h11
  have h94 : CO V W V := Or.inr (Or.inl h88)
  have h95 : NC V m j := «lemma:NChelper» V W j V m h92 h94 h93 h81
  have h96 : NC j V m := («lemma:NCorder» V m j h95).2.2.1
  have h97 : TR j V m := h96
  have h98 : RA V j U := «lemma:ray5» V U j h10
  have h99 : RA V m W := «lemma:ray5» V W m h11
  obtain ⟨Z, h100⟩ := «lemma:crossbar» j V m k U W h97 h32 h98 h99
  have h101 : RA V k Z := h100.1
  have h102 : BE U Z W := h100.2
  have h103 : EA A B C J Q K := «lemma:equalangleshelper» A B C P Q X J K h4 h8 h18
  have h104 : EA A B C j V k := «lemma:equalanglestransitive» A B C J Q K j V k h103 h63
  have h105 : EA A B C U V Z := «lemma:equalangleshelper» A B C j V k U Z h104 h98 h101
  have h106 : EA D E F K Q M := «lemma:equalangleshelper» D E F X Q R K M h5 h18 h9
  have h107 : EA D E F k V m := «lemma:equalanglestransitive» D E F K Q M k V m h106 h84
  have h108 : EA D E F Z V W := «lemma:equalangleshelper» D E F k V m Z W h107 h101 h99
  have h109 : AS A B C D E F U V W := ⟨Z, h105, h108, h102⟩
  exact h109

end Euclid
