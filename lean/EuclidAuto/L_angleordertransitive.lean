import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_angledistinct
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_collinear4
import EuclidAuto.L_crossbar
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleordertransitive» (A B C D E F P Q R : 𝕄) (h1 : AO A B C D E F) (h2 : AO D E F P Q R) :
    AO A B C P Q R := by
  obtain ⟨U, W, V, h3⟩ := id h2
  have h8 : NE Q W := («lemma:angledistinct» P Q W D E F (by bk)).2.1
  have h11 : RA Q W W := «lemma:ray4» Q W W (Or.inr (Or.inl (show W = W by bk))) h8
  have h13 : EA D E F U Q W := «lemma:equalangleshelper» D E F P Q W U W (by bk) (by bk) (by bk)
  have h15 : AO A B C U Q W := «lemma:angleorderrespectscongruence» A B C D E F U Q W h1 (by bk)
  obtain ⟨S, H, T, h16⟩ := id h15
  have h18 : RA Q U P := «lemma:ray5» Q P U (by bk)
  have h21 : NE Q H := («lemma:angledistinct» A B C U Q H (by bk)).2.2.2.2.1
  have h23 : RA Q H H := «lemma:ray4» Q H H (Or.inr (Or.inl (show H = H by bk))) h21
  have h24 : EA A B C P Q H := «lemma:equalangleshelper» A B C U Q H P H (by bk) h18 h23
  have h28 : EA D E F P Q T := «lemma:equalangleshelper» D E F U Q W P T (by bk) (by bk) (by bk)
  have h29 : NC P Q T := «lemma:equalanglesNC» D E F P Q T h28
  have h32 : NE Q P := «lemma:ray2» Q P U (by bk)
  have h33 : RA Q T W := «lemma:ray5» Q W T (by bk)
  have h48 : NC S Q T := by
    have hf : (CO S Q T) → False := by
      intro h34
      have h35 : CO Q U S := «lemma:rayimpliescollinear» Q U S (by bk)
      have h38 : CO Q P U := «lemma:rayimpliescollinear» Q P U (by bk)
      have h40 : NE Q U := «lemma:raystrict» Q P U (by bk)
      have h42 : CO Q S P := «lemma:collinear4» U Q S P (by bk) (by bk) (by bk)
      have h44 : NE Q S := «lemma:raystrict» Q U S (by bk)
      have h46 : CO Q T P := «lemma:collinear4» S Q T P h34 (by bk) (by bk)
      exact nc_co_false h29 (show CO P Q T by bk)
    exact nc_of_not_co hf
  have h49 : TR S Q T := h48
  have h50 : RA Q S U := «lemma:ray5» Q U S (by bk)
  obtain ⟨K, h52⟩ := «lemma:crossbar» S Q T H U W h49 (by bk) h50 (by bk)
  have h56 : BE U K V := «lemma:3.6b» U K W V (by bk) (by bk)
  have h59 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl (show P = P by bk))) h32
  have h60 : EA A B C P Q K := «lemma:equalangleshelper» A B C P Q H P K (by bk) h59 (by bk)
  have h61 : AO A B C P Q R := ⟨U, K, V, h56, (show RA Q P U by bk), (show RA Q R V by bk), h60⟩
  exact h61

end Euclid
