import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_crossbar
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_midpointunique
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglebisectorunique» (P Q R A B C a b c : 𝕄) (h1 : DA P Q R A B C) (h2 : DA P Q R a b c) :
    EA A B C a b c := by
  have h3 : AS A B C A B C P Q R := «lemma:doublesum2» P Q R A B C h1
  have h4 : AS a b c a b c P Q R := «lemma:doublesum2» P Q R a b c h2
  obtain ⟨X, h5⟩ := id h3
  obtain ⟨Y, h9⟩ := id h4
  have h13 : NC P Q R := «lemma:anglesumNC» a b c a b c P Q R h4
  obtain ⟨Z, h16⟩ := «lemma:layoff» Q R Q P (by bk) (by bk)
  have h19 : TR P Q R := h13
  have h21 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  obtain ⟨T, h22⟩ := «lemma:crossbar» P Q R X P Z h19 (by bk) h21 (by bk)
  have h29 : CO P R P := Or.inr (Or.inl (show P = P by bk))
  have h30 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P X R by bk))))))
  have h31 : NC P X Q := «lemma:NChelper» P R Q P X (by bk) h29 h30 (by bk)
  have h36 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h38 : NE Q T := «lemma:raystrict» Q X T (by bk)
  have h39 : RA Q T T := «lemma:ray4» Q T T (Or.inr (Or.inl (show T = T by bk))) h38
  have h43 : EA P Q X P Q T := ⟨P, T, P, T, h36, (show RA Q X T by bk), h36, h39, (show EE Q P Q P by bk), (show EE Q T Q T by bk), (show EE P T P T by bk), (show NC P Q X by bk)⟩
  have h44 : EA A B C P Q T := «lemma:equalanglestransitive» A B C P Q X P Q T (by bk) h43
  have h47 : NE Q Z := «lemma:raystrict» Q R Z (by bk)
  have h48 : RA Q Z Z := «lemma:ray4» Q Z Z (Or.inr (Or.inl (show Z = Z by bk))) h47
  have h53 : CO P R X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P X R by bk))))))
  have h55 : CO P R R := Or.inr (Or.inr (Or.inl (show R = R by bk)))
  have h58 : NC X R Q := «lemma:NChelper» P R Q X R (by bk) h53 h55 (by bk)
  have h60 : EA X Q R T Q Z := ⟨T, Z, T, Z, (show RA Q X T by bk), (show RA Q R Z by bk), h39, h48, (show EE Q T Q T by bk), (show EE Q Z Q Z by bk), (show EE T Z T Z by bk), (show NC X Q R by bk)⟩
  have h61 : EA A B C T Q Z := «lemma:equalanglestransitive» A B C X Q R T Q Z (by bk) h60
  have h63 : EA T Q Z P Q T := «lemma:equalanglestransitive» T Q Z A B C P Q T (by bk) h44
  have h65 : NC T Q Z := «lemma:equalanglesNC» P Q T T Q Z (by bk)
  have h67 : EA P Q T Z Q T := «lemma:equalanglestransitive» P Q T T Q Z Z Q T (by bk) (by bk)
  have h71 : EA P Q T Z Q T := «lemma:equalanglestransitive» P Q T T Q Z Z Q T (by bk) (by bk)
  have h72 : (EE P T Z T) ∧ (EA Q P T Q Z T) ∧ (EA Q T P Q T Z) := «proposition:04» Q P Q Z T T (by bk) (by bk) h71
  obtain ⟨S, h74⟩ := «lemma:crossbar» P Q R Y P Z h19 (by bk) h36 (by bk)
  have h78 : CO P R Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P Y R by bk))))))
  have h79 : NC P Y Q := «lemma:NChelper» P R Q P Y (by bk) h29 h78 (by bk)
  have h85 : NE Q S := «lemma:raystrict» Q Y S (by bk)
  have h86 : RA Q S S := «lemma:ray4» Q S S (Or.inr (Or.inl (show S = S by bk))) h85
  have h90 : EA P Q Y P Q S := ⟨P, S, P, S, h36, (show RA Q Y S by bk), h36, h86, (show EE Q P Q P by bk), (show EE Q S Q S by bk), (show EE P S P S by bk), (show NC P Q Y by bk)⟩
  have h91 : EA a b c P Q S := «lemma:equalanglestransitive» a b c P Q Y P Q S (by bk) h90
  have h94 : CO P R Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE P Y R by bk))))))
  have h97 : NC Y R Q := «lemma:NChelper» P R Q Y R (by bk) h94 h55 (by bk)
  have h99 : EA Y Q R S Q Z := ⟨S, Z, S, Z, (show RA Q Y S by bk), (show RA Q R Z by bk), h86, h48, (show EE Q S Q S by bk), (show EE Q Z Q Z by bk), (show EE S Z S Z by bk), (show NC Y Q R by bk)⟩
  have h100 : EA a b c S Q Z := «lemma:equalanglestransitive» a b c Y Q R S Q Z (by bk) h99
  have h102 : EA S Q Z P Q S := «lemma:equalanglestransitive» S Q Z a b c P Q S (by bk) h91
  have h104 : NC S Q Z := «lemma:equalanglesNC» P Q S S Q Z (by bk)
  have h106 : EA P Q S Z Q S := «lemma:equalanglestransitive» P Q S S Q Z Z Q S (by bk) (by bk)
  have h109 : EA P Q S Z Q S := «lemma:equalanglestransitive» P Q S S Q Z Z Q S (by bk) (by bk)
  have h110 : (EE P S Z S) ∧ (EA Q P S Q Z S) ∧ (EA Q S P Q S Z) := «proposition:04» Q P Q Z S S (by bk) (by bk) h109
  have h114 : MI P T Z := ⟨(show BE P T Z by bk), (show EE P T T Z by bk)⟩
  have h115 : MI P S Z := ⟨(show BE P S Z by bk), (show EE P S S Z by bk)⟩
  have h116 : T = S := «lemma:midpointunique» P T Z S h114 h115
  have h119 : CO Q X T := «lemma:rayimpliescollinear» Q X T (by bk)
  have h120 : NE Q X := «lemma:ray2» Q X T (by bk)
  have h121 : NE Q T := «lemma:raystrict» Q X T (by bk)
  have h123 : CO Q X Q := Or.inr (Or.inl (show Q = Q by bk))
  have h124 : NC Q T P := «lemma:NChelper» Q X P Q T (by bk) h123 h119 h121
  have h126 : EE P T P S := by have hr := (show EE P T P T by bk); subst h116; exact hr
  have h127 : EE Q T Q S := by have hr := (show EE Q T Q T by bk); subst h116; exact hr
  have h128 : EA P Q T P Q S := ⟨P, T, P, S, h36, h39, h36, h86, (show EE Q P Q P by bk), h127, h126, (show NC P Q T by bk)⟩
  have h129 : EA A B C P Q S := «lemma:equalanglestransitive» A B C P Q T P Q S h44 h128
  have h131 : EA A B C a b c := «lemma:equalanglestransitive» A B C P Q S a b c h129 (by bk)
  exact h131

end Euclid
