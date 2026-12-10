import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_angledistinct
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleordertransitive» (A B C D E F P Q R : 𝕄) (h1 : AO A B C D E F) (h2 : AO D E F P Q R) :
    AO A B C P Q R := by
  obtain ⟨U, W, V, h3⟩ := id h2
  have h4 : RA Q P U := h3.2.1
  have h5 : RA Q R V := h3.2.2.1
  have h6 : EA D E F P Q W := h3.2.2.2
  have h7 : EA P Q W D E F := «lemma:equalanglessymmetric» D E F P Q W h6
  have h8 : NE Q W := («lemma:angledistinct» P Q W D E F h7).2.1
  have h9 : EA D E F P Q W := h3.2.2.2
  have h10 : W = W := «cn:equalityreflexive» W
  have h11 : RA Q W W := «lemma:ray4» Q W W (Or.inr (Or.inl h10)) h8
  have h12 : RA Q W W := h11
  have h13 : EA D E F U Q W := «lemma:equalangleshelper» D E F P Q W U W h9 h4 h12
  have h14 : EA U Q W D E F := «lemma:equalanglessymmetric» D E F U Q W h13
  have h15 : AO A B C U Q W := «lemma:angleorderrespectscongruence» A B C D E F U Q W h1 h14
  obtain ⟨S, H, T, h16⟩ := id h15
  have h17 : RA Q P U := h3.2.1
  have h18 : RA Q U P := «lemma:ray5» Q P U h17
  have h19 : RA Q U S := h16.2.1
  have h20 : EA A B C U Q H := h16.2.2.2
  have h21 : NE Q H := («lemma:angledistinct» A B C U Q H h20).2.2.2.2.1
  have h22 : H = H := «cn:equalityreflexive» H
  have h23 : RA Q H H := «lemma:ray4» Q H H (Or.inr (Or.inl h22)) h21
  have h24 : EA A B C P Q H := «lemma:equalangleshelper» A B C U Q H P H h20 h18 h23
  have h25 : EA D E F U Q W := h13
  have h26 : RA Q U P := h18
  have h27 : RA Q W T := h16.2.2.1
  have h28 : EA D E F P Q T := «lemma:equalangleshelper» D E F U Q W P T h25 h26 h27
  have h29 : NC P Q T := «lemma:equalanglesNC» D E F P Q T h28
  have h30 : BE S H T := h16.1
  have h31 : RA Q P U := h3.2.1
  have h32 : NE Q P := «lemma:ray2» Q P U h31
  have h33 : RA Q T W := «lemma:ray5» Q W T h27
  have h48 : NC S Q T := by
    have hf : (CO S Q T) → False := by
      intro h34
      have h35 : CO Q U S := «lemma:rayimpliescollinear» Q U S h19
      have h36 : CO U Q S := («lemma:collinearorder» Q U S h35).1
      have h37 : RA Q P U := h3.2.1
      have h38 : CO Q P U := «lemma:rayimpliescollinear» Q P U h37
      have h39 : CO U Q P := («lemma:collinearorder» Q P U h38).2.2.1
      have h40 : NE Q U := «lemma:raystrict» Q P U h37
      have h41 : NE U Q := «lemma:inequalitysymmetric» Q U h40
      have h42 : CO Q S P := «lemma:collinear4» U Q S P h36 h39 h41
      have h43 : CO S Q P := («lemma:collinearorder» Q S P h42).1
      have h44 : NE Q S := «lemma:raystrict» Q U S h19
      have h45 : NE S Q := «lemma:inequalitysymmetric» Q S h44
      have h46 : CO Q T P := «lemma:collinear4» S Q T P h34 h43 h45
      have h47 : CO P Q T := («lemma:collinearorder» Q T P h46).2.2.1
      exact nc_co_false h29 h47
    exact nc_of_not_co hf
  have h49 : TR S Q T := h48
  have h50 : RA Q S U := «lemma:ray5» Q U S h19
  have h51 : RA Q T W := h33
  obtain ⟨K, h52⟩ := «lemma:crossbar» S Q T H U W h49 h30 h50 h51
  have h53 : RA Q H K := h52.1
  have h54 : BE U K W := h52.2
  have h55 : BE U W V := h3.1
  have h56 : BE U K V := «lemma:3.6b» U K W V h54 h55
  have h57 : EA A B C P Q H := h24
  have h58 : P = P := «cn:equalityreflexive» P
  have h59 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl h58)) h32
  have h60 : EA A B C P Q K := «lemma:equalangleshelper» A B C P Q H P K h57 h59 h53
  have h61 : AO A B C P Q R := ⟨U, K, V, h56, h31, h5, h60⟩
  exact h61

end Euclid
