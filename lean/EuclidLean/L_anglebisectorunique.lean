import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_anglesumNC
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_layoff
import EuclidLean.L_midpointunique
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglebisectorunique» (P Q R A B C a b c : 𝕄) (h1 : DA P Q R A B C) (h2 : DA P Q R a b c) :
    EA A B C a b c := by
  have h3 : AS A B C A B C P Q R := «lemma:doublesum2» P Q R A B C h1
  have h4 : AS a b c a b c P Q R := «lemma:doublesum2» P Q R a b c h2
  obtain ⟨X, h5⟩ := id h3
  have h6 : EA A B C P Q X := h5.1
  have h7 : EA A B C X Q R := h5.2.1
  have h8 : BE P X R := h5.2.2
  obtain ⟨Y, h9⟩ := id h4
  have h10 : EA a b c P Q Y := h9.1
  have h11 : EA a b c Y Q R := h9.2.1
  have h12 : BE P Y R := h9.2.2
  have h13 : NC P Q R := «lemma:anglesumNC» a b c a b c P Q R h4
  have h14 : NE Q R := («lemma:NCdistinct» P Q R h13).2.1
  have h15 : NE Q P := («lemma:NCdistinct» P Q R h13).2.2.2.1
  obtain ⟨Z, h16⟩ := «lemma:layoff» Q R Q P h14 h15
  have h17 : RA Q R Z := h16.1
  have h18 : EE Q Z Q P := h16.2
  have h19 : TR P Q R := h13
  have h20 : P = P := «cn:equalityreflexive» P
  have h21 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl h20)) h15
  obtain ⟨T, h22⟩ := «lemma:crossbar» P Q R X P Z h19 h8 h21 h17
  have h23 : RA Q X T := h22.1
  have h24 : BE P T Z := h22.2
  have h25 : NC P R Q := («lemma:NCorder» P Q R h13).2.2.2.1
  have h26 : NE P R := («lemma:NCdistinct» P R Q h25).1
  have h27 : NE P X := («lemma:betweennotequal» P X R h8).2.1
  have h28 : P = P := «cn:equalityreflexive» P
  have h29 : CO P R P := Or.inr (Or.inl h28)
  have h30 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h31 : NC P X Q := «lemma:NChelper» P R Q P X h25 h29 h30 h27
  have h32 : NC P Q X := («lemma:NCorder» P X Q h31).2.2.2.1
  have h33 : X = X := «cn:equalityreflexive» X
  have h34 : NE Q X := («lemma:NCdistinct» P Q X h32).2.1
  have h35 : RA Q X T := h22.1
  have h36 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl h28)) h15
  have h37 : T = T := «cn:equalityreflexive» T
  have h38 : NE Q T := «lemma:raystrict» Q X T h35
  have h39 : RA Q T T := «lemma:ray4» Q T T (Or.inr (Or.inl h37)) h38
  have h40 : EE Q T Q T := «cn:congruencereflexive» Q T
  have h41 : EE Q P Q P := «cn:congruencereflexive» Q P
  have h42 : EE P T P T := «cn:congruencereflexive» P T
  have h43 : EA P Q X P Q T := ⟨P, T, P, T, h36, h35, h36, h39, h41, h40, h42, h32⟩
  have h44 : EA A B C P Q T := «lemma:equalanglestransitive» A B C P Q X P Q T h6 h43
  have h45 : RA Q X T := h22.1
  have h46 : Z = Z := «cn:equalityreflexive» Z
  have h47 : NE Q Z := «lemma:raystrict» Q R Z h17
  have h48 : RA Q Z Z := «lemma:ray4» Q Z Z (Or.inr (Or.inl h46)) h47
  have h49 : RA Q R Z := h16.1
  have h50 : EE Q Z Q Z := «cn:congruencereflexive» Q Z
  have h51 : EE T Z T Z := «cn:congruencereflexive» T Z
  have h52 : NC P R Q := («lemma:NCorder» P Q R h13).2.2.2.1
  have h53 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h54 : R = R := «cn:equalityreflexive» R
  have h55 : CO P R R := Or.inr (Or.inr (Or.inl h54))
  have h56 : NE P X := («lemma:betweennotequal» P X R h8).2.1
  have h57 : NE X R := («lemma:betweennotequal» P X R h8).1
  have h58 : NC X R Q := «lemma:NChelper» P R Q X R h52 h53 h55 h57
  have h59 : NC X Q R := («lemma:NCorder» X R Q h58).2.2.2.1
  have h60 : EA X Q R T Q Z := ⟨T, Z, T, Z, h45, h49, h39, h48, h40, h50, h51, h59⟩
  have h61 : EA A B C T Q Z := «lemma:equalanglestransitive» A B C X Q R T Q Z h7 h60
  have h62 : EA T Q Z A B C := «lemma:equalanglessymmetric» A B C T Q Z h61
  have h63 : EA T Q Z P Q T := «lemma:equalanglestransitive» T Q Z A B C P Q T h62 h44
  have h64 : EA P Q T T Q Z := «lemma:equalanglessymmetric» T Q Z P Q T h63
  have h65 : NC T Q Z := «lemma:equalanglesNC» P Q T T Q Z h64
  have h66 : EA T Q Z Z Q T := «lemma:ABCequalsCBA» T Q Z h65
  have h67 : EA P Q T Z Q T := «lemma:equalanglestransitive» P Q T T Q Z Z Q T h64 h66
  have h68 : EE Q T Q T := «cn:congruencereflexive» Q T
  have h69 : EE Q P Q Z := «lemma:congruencesymmetric» Q Z Q P h18
  have h70 : EA T Q Z Z Q T := «lemma:ABCequalsCBA» T Q Z h65
  have h71 : EA P Q T Z Q T := «lemma:equalanglestransitive» P Q T T Q Z Z Q T h64 h70
  have h72 : (EE P T Z T) ∧ (EA Q P T Q Z T) ∧ (EA Q T P Q T Z) := «proposition:04» Q P Q Z T T h69 h68 h71
  have h73 : EE P T Z T := h72.1
  obtain ⟨S, h74⟩ := «lemma:crossbar» P Q R Y P Z h19 h12 h36 h49
  have h75 : RA Q Y S := h74.1
  have h76 : BE P S Z := h74.2
  have h77 : NE P Y := («lemma:betweennotequal» P Y R h12).2.1
  have h78 : CO P R Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h12)))))
  have h79 : NC P Y Q := «lemma:NChelper» P R Q P Y h52 h29 h78 h77
  have h80 : NC P Q Y := («lemma:NCorder» P Y Q h79).2.2.2.1
  have h81 : Y = Y := «cn:equalityreflexive» Y
  have h82 : NE Q Y := («lemma:NCdistinct» P Q Y h80).2.1
  have h83 : RA Q Y S := h74.1
  have h84 : S = S := «cn:equalityreflexive» S
  have h85 : NE Q S := «lemma:raystrict» Q Y S h83
  have h86 : RA Q S S := «lemma:ray4» Q S S (Or.inr (Or.inl h84)) h85
  have h87 : EE Q S Q S := «cn:congruencereflexive» Q S
  have h88 : EE P S P S := «cn:congruencereflexive» P S
  have h89 : NC P Q Y := («lemma:NCorder» P Y Q h79).2.2.2.1
  have h90 : EA P Q Y P Q S := ⟨P, S, P, S, h36, h83, h36, h86, h41, h87, h88, h89⟩
  have h91 : EA a b c P Q S := «lemma:equalanglestransitive» a b c P Q Y P Q S h10 h90
  have h92 : RA Q Y S := h74.1
  have h93 : EE S Z S Z := «cn:congruencereflexive» S Z
  have h94 : CO P R Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h12)))))
  have h95 : NE P Y := («lemma:betweennotequal» P Y R h12).2.1
  have h96 : NE Y R := («lemma:betweennotequal» P Y R h12).1
  have h97 : NC Y R Q := «lemma:NChelper» P R Q Y R h52 h94 h55 h96
  have h98 : NC Y Q R := («lemma:NCorder» Y R Q h97).2.2.2.1
  have h99 : EA Y Q R S Q Z := ⟨S, Z, S, Z, h92, h49, h86, h48, h87, h50, h93, h98⟩
  have h100 : EA a b c S Q Z := «lemma:equalanglestransitive» a b c Y Q R S Q Z h11 h99
  have h101 : EA S Q Z a b c := «lemma:equalanglessymmetric» a b c S Q Z h100
  have h102 : EA S Q Z P Q S := «lemma:equalanglestransitive» S Q Z a b c P Q S h101 h91
  have h103 : EA P Q S S Q Z := «lemma:equalanglessymmetric» S Q Z P Q S h102
  have h104 : NC S Q Z := «lemma:equalanglesNC» P Q S S Q Z h103
  have h105 : EA S Q Z Z Q S := «lemma:ABCequalsCBA» S Q Z h104
  have h106 : EA P Q S Z Q S := «lemma:equalanglestransitive» P Q S S Q Z Z Q S h103 h105
  have h107 : EE Q S Q S := «cn:congruencereflexive» Q S
  have h108 : EA S Q Z Z Q S := «lemma:ABCequalsCBA» S Q Z h104
  have h109 : EA P Q S Z Q S := «lemma:equalanglestransitive» P Q S S Q Z Z Q S h103 h108
  have h110 : (EE P S Z S) ∧ (EA Q P S Q Z S) ∧ (EA Q S P Q S Z) := «proposition:04» Q P Q Z S S h69 h107 h109
  have h111 : EE P S Z S := h110.1
  have h112 : EE P T T Z := («lemma:congruenceflip» P T Z T h73).2.2
  have h113 : EE P S S Z := («lemma:congruenceflip» P S Z S h111).2.2
  have h114 : MI P T Z := ⟨h24, h112⟩
  have h115 : MI P S Z := ⟨h76, h113⟩
  have h116 : T = S := «lemma:midpointunique» P T Z S h114 h115
  have h117 : NC P Q X := h32
  have h118 : NC Q X P := («lemma:NCorder» P Q X h117).2.1
  have h119 : CO Q X T := «lemma:rayimpliescollinear» Q X T h45
  have h120 : NE Q X := «lemma:ray2» Q X T h45
  have h121 : NE Q T := «lemma:raystrict» Q X T h45
  have h122 : Q = Q := «cn:equalityreflexive» Q
  have h123 : CO Q X Q := Or.inr (Or.inl h122)
  have h124 : NC Q T P := «lemma:NChelper» Q X P Q T h118 h123 h119 h121
  have h125 : NC P Q T := («lemma:NCorder» Q T P h124).2.2.1
  have h126 : EE P T P S := by subst h116; exact h42
  have h127 : EE Q T Q S := by subst h116; exact h40
  have h128 : EA P Q T P Q S := ⟨P, T, P, S, h36, h39, h36, h86, h41, h127, h126, h125⟩
  have h129 : EA A B C P Q S := «lemma:equalanglestransitive» A B C P Q T P Q S h44 h128
  have h130 : EA P Q S a b c := «lemma:equalanglessymmetric» a b c P Q S h91
  have h131 : EA A B C a b c := «lemma:equalanglestransitive» A B C P Q S a b c h129 h130
  exact h131

end Euclid
