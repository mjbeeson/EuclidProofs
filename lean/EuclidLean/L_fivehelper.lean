import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_supplements

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:fivehelper» (A B C D E F P Q R U V W : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : RT A B C U V W) :
    AO D E F U V W := by
  obtain ⟨X, h3⟩ := id h1
  have h4 : EA A B C P Q X := h3.1
  have h5 : EA D E F X Q R := h3.2.1
  have h6 : BE P X R := h3.2.2
  obtain ⟨G, H, I, J, K, h7⟩ := id h2
  have h8 : SU G H J K I := h7.1
  have h9 : EA A B C G H J := h7.2.1
  have h10 : EA U V W K H I := h7.2.2
  have h11 : NC P Q X := «lemma:equalanglesNC» A B C P Q X h4
  have h12 : NE P Q := («lemma:NCdistinct» P Q X h11).1
  have h13 : NE Q P := «lemma:inequalitysymmetric» P Q h12
  obtain ⟨S, h14⟩ := «lemma:extension» P Q P Q h12 h12
  have h15 : BE P Q S := h14.1
  have h16 : EE Q S P Q := h14.2
  have h17 : BE S Q P := «axiom:betweennesssymmetry» P Q S h15
  obtain ⟨M, N, a, c, h18⟩ := id h4
  have h19 : RA B A M := h18.1
  have h20 : RA B C N := h18.2.1
  have h21 : RA Q P a := h18.2.2.1
  have h22 : RA Q X c := h18.2.2.2.1
  have h23 : EE B M Q a := h18.2.2.2.2.1
  have h24 : EE B N Q c := h18.2.2.2.2.2.1
  have h25 : EE M N a c := h18.2.2.2.2.2.2.1
  have h26 : NC A B C := h18.2.2.2.2.2.2.2
  obtain ⟨O, T, d, f, h27⟩ := id h5
  have h28 : RA E D O := h27.1
  have h29 : RA E F T := h27.2.1
  have h30 : RA Q X d := h27.2.2.1
  have h31 : RA Q R f := h27.2.2.2.1
  have h32 : EE E O Q d := h27.2.2.2.2.1
  have h33 : EE E T Q f := h27.2.2.2.2.2.1
  have h34 : EE O T d f := h27.2.2.2.2.2.2.1
  have h35 : NC D E F := h27.2.2.2.2.2.2.2
  have h36 : NC X Q R := «lemma:equalanglesNC» D E F X Q R h5
  have h37 : NC X R Q := («lemma:NCorder» X Q R h36).2.2.2.1
  have h38 : R = R := «cn:equalityreflexive» R
  have h39 : CO X R R := Or.inr (Or.inr (Or.inl h38))
  have h40 : BE R X P := «axiom:betweennesssymmetry» P X R h6
  have h41 : CO X R P := Or.inr (Or.inr (Or.inr (Or.inl h40)))
  have h42 : NE P R := («lemma:betweennotequal» P X R h6).2.2
  have h43 : NE R P := «lemma:inequalitysymmetric» P R h42
  have h44 : NC R P Q := «lemma:NChelper» X R Q R P h37 h39 h41 h43
  have h45 : NC Q P R := («lemma:NCorder» R P Q h44).2.2.2.2
  have h46 : P = P := «cn:equalityreflexive» P
  have h47 : CO Q P P := Or.inr (Or.inr (Or.inl h46))
  have h48 : CO Q P S := Or.inr (Or.inr (Or.inr (Or.inl h15)))
  have h49 : NE P S := («lemma:betweennotequal» P Q S h15).2.2
  have h50 : NE S P := «lemma:inequalitysymmetric» P S h49
  have h51 : NC S P R := «lemma:NChelper» Q P R S P h45 h48 h47 h50
  have h52 : NC R P S := («lemma:NCorder» S P R h51).2.2.2.2
  obtain ⟨Y, h53⟩ := «postulate:Pasch-inner» S Q P R X h17 h40 h51
  have h54 : BE S Y X := h53.1
  have h55 : BE R Y Q := h53.2
  have h56 : NE Q X := «lemma:ray2» Q X d h30
  have h57 : NE X Q := «lemma:inequalitysymmetric» Q X h56
  have h58 : NE Q d := «lemma:raystrict» Q X d h30
  have h59 : NE d Q := «lemma:inequalitysymmetric» Q d h58
  have h60 : NE Q S := («lemma:betweennotequal» P Q S h15).1
  have h61 : NE Q R := («lemma:NCdistinct» X Q R h36).2.1
  have h62 : CO Q X d := «lemma:rayimpliescollinear» Q X d h30
  have h63 : CO X Q d := («lemma:collinearorder» Q X d h62).1
  have h64 : Q = Q := «cn:equalityreflexive» Q
  have h65 : CO X Q Q := Or.inr (Or.inr (Or.inl h64))
  have h66 : NC d Q R := «lemma:NChelper» X Q R d Q h36 h63 h65 h59
  have h67 : d = d := «cn:equalityreflexive» d
  have h68 : RA Q d d := «lemma:ray4» Q d d (Or.inr (Or.inl h67)) h58
  have h69 : RA Q d X := «lemma:ray5» Q X d h30
  have h70 : S = S := «cn:equalityreflexive» S
  have h71 : RA Q S S := «lemma:ray4» Q S S (Or.inr (Or.inl h70)) h60
  have h72 : BE Q Y R := «axiom:betweennesssymmetry» R Y Q h55
  have h73 : RA Q R Y := «lemma:ray4» Q Y R (Or.inl h72) h61
  have h74 : EA d Q R d Q R := «lemma:equalanglesreflexive» d Q R h66
  have h75 : EA d Q R d Q Y := «lemma:equalangleshelper» d Q R d Q R d Y h74 h68 h73
  have h76 : BE X Y S := «axiom:betweennesssymmetry» S Y X h54
  have h77 : AO d Q R d Q S := ⟨X, Y, S, h76, h69, h71, h75⟩
  have h78 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl h38)) h61
  have h79 : EA D E F d Q R := «lemma:equalangleshelper» D E F X Q R d R h5 h30 h78
  have h80 : AO D E F d Q S := «lemma:angleorderrespectscongruence2» d Q R d Q S D E F h77 h79
  have h81 : NE A B := («lemma:NCdistinct» A B C h26).1
  have h82 : NE B A := «lemma:inequalitysymmetric» A B h81
  have h83 : NE B C := («lemma:NCdistinct» A B C h26).2.1
  have h84 : NE C B := «lemma:inequalitysymmetric» B C h83
  obtain ⟨L, h85⟩ := «lemma:extension» A B A B h81 h81
  have h86 : BE A B L := h85.1
  have h87 : EE B L A B := h85.2
  have h88 : EA P Q X A B C := «lemma:equalanglessymmetric» A B C P Q X h4
  have h89 : SU P Q X d S := ⟨h30, h15⟩
  have h90 : C = C := «cn:equalityreflexive» C
  have h91 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h90)) h83
  have h92 : SU A B C C L := ⟨h91, h86⟩
  have h93 : EA d Q S C B L := «lemma:supplements» P Q X A B C d S C L h88 h89 h92
  have h94 : EA C B L K H I := «lemma:supplements» A B C G H J C L K I h9 h92 h8
  have h95 : EA K H I U V W := «lemma:equalanglessymmetric» U V W K H I h10
  have h96 : EA C B L U V W := «lemma:equalanglestransitive» C B L K H I U V W h94 h95
  have h97 : EA d Q S U V W := «lemma:equalanglestransitive» d Q S C B L U V W h93 h96
  have h98 : EA U V W d Q S := «lemma:equalanglessymmetric» d Q S U V W h97
  have h99 : AO D E F U V W := «lemma:angleorderrespectscongruence» D E F d Q S U V W h80 h98
  exact h99

end Euclid
