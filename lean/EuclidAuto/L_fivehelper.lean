import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleorderrespectscongruence
import EuclidAuto.L_angleorderrespectscongruence2
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.L_supplements
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:fivehelper» (A B C D E F P Q R U V W : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : RT A B C U V W) :
    AO D E F U V W := by
  obtain ⟨X, h3⟩ := id h1
  obtain ⟨G, H, I, J, K, h7⟩ := id h2
  have h11 : NC P Q X := «lemma:equalanglesNC» A B C P Q X (by bk)
  obtain ⟨S, h14⟩ := «lemma:extension» P Q P Q (by bk) (by bk)
  obtain ⟨M, N, a, c, h18⟩ := (show EA A B C P Q X by bk)
  obtain ⟨O, T, d, f, h27⟩ := (show EA D E F X Q R by bk)
  have h36 : NC X Q R := «lemma:equalanglesNC» D E F X Q R (by bk)
  have h39 : CO X R R := Or.inr (Or.inr (Or.inl (show R = R by bk)))
  have h41 : CO X R P := Or.inr (Or.inr (Or.inr (Or.inl (show BE R X P by bk))))
  have h44 : NC R P Q := «lemma:NChelper» X R Q R P (by bk) h39 h41 (by bk)
  have h47 : CO Q P P := Or.inr (Or.inr (Or.inl (show P = P by bk)))
  have h48 : CO Q P S := Or.inr (Or.inr (Or.inr (Or.inl (show BE P Q S by bk))))
  have h51 : NC S P R := «lemma:NChelper» Q P R S P (by bk) h48 h47 (by bk)
  obtain ⟨Y, h53⟩ := «postulate:Pasch-inner» S Q P R X (by bk) (by bk) h51
  have h56 : NE Q X := «lemma:ray2» Q X d (by bk)
  have h58 : NE Q d := «lemma:raystrict» Q X d (by bk)
  have h62 : CO Q X d := «lemma:rayimpliescollinear» Q X d (by bk)
  have h65 : CO X Q Q := Or.inr (Or.inr (Or.inl (show Q = Q by bk)))
  have h66 : NC d Q R := «lemma:NChelper» X Q R d Q h36 (by bk) h65 (by bk)
  have h68 : RA Q d d := «lemma:ray4» Q d d (Or.inr (Or.inl (show d = d by bk))) h58
  have h69 : RA Q d X := «lemma:ray5» Q X d (by bk)
  have h71 : RA Q S S := «lemma:ray4» Q S S (Or.inr (Or.inl (show S = S by bk))) (by bk)
  have h73 : RA Q R Y := «lemma:ray4» Q Y R (Or.inl (show BE Q Y R by bk)) (by bk)
  have h75 : EA d Q R d Q Y := «lemma:equalangleshelper» d Q R d Q R d Y (by bk) h68 h73
  have h77 : AO d Q R d Q S := ⟨X, Y, S, (show BE X Y S by bk), h69, h71, h75⟩
  have h78 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl (show R = R by bk))) (by bk)
  have h79 : EA D E F d Q R := «lemma:equalangleshelper» D E F X Q R d R (by bk) (by bk) h78
  have h80 : AO D E F d Q S := «lemma:angleorderrespectscongruence2» d Q R d Q S D E F h77 h79
  obtain ⟨L, h85⟩ := «lemma:extension» A B A B (by bk) (by bk)
  have h89 : SU P Q X d S := ⟨(show RA Q X d by bk), (show BE P Q S by bk)⟩
  have h91 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h92 : SU A B C C L := ⟨h91, (show BE A B L by bk)⟩
  have h93 : EA d Q S C B L := «lemma:supplements» P Q X A B C d S C L (by bk) h89 h92
  have h94 : EA C B L K H I := «lemma:supplements» A B C G H J C L K I (by bk) h92 (by bk)
  have h96 : EA C B L U V W := «lemma:equalanglestransitive» C B L K H I U V W h94 (by bk)
  have h97 : EA d Q S U V W := «lemma:equalanglestransitive» d Q S C B L U V W h93 h96
  have h99 : AO D E F U V W := «lemma:angleorderrespectscongruence» D E F d Q S U V W h80 (by bk)
  exact h99

end Euclid
