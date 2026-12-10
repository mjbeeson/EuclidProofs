import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_raystrict
import EuclidAuto.Prop03
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderrespectscongruence» (A B C D E F P Q R : 𝕄) (h1 : AO A B C D E F) (h2 : EA P Q R D E F) :
    AO A B C P Q R := by
  obtain ⟨G, H, J, h3⟩ := id h1
  have h8 : (NE P Q) ∧ (NE Q R) ∧ (NE P R) ∧ (NE D E) ∧ (NE E F) ∧ (NE D F) := «lemma:angledistinct» P Q R D E F h2
  have h12 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE D E) ∧ (NE E H) ∧ (NE D H) := «lemma:angledistinct» A B C D E H (by bk)
  have h13 : NE E G := «lemma:raystrict» E D G (by bk)
  obtain ⟨U, h14⟩ := «lemma:layoff» Q P E G (by bk) h13
  have h16 : NE E J := «lemma:raystrict» E F J (by bk)
  obtain ⟨V, h17⟩ := «lemma:layoff» Q R E J (by bk) h16
  have h20 : LT G H G J := ⟨H, (show BE G H J by bk), (show EE G H G H by bk)⟩
  have h24 : EA D E F U Q V := «lemma:equalangleshelper» D E F P Q R U V (by bk) (by bk) (by bk)
  have h28 : EA U Q V G E J := «lemma:equalangleshelper» U Q V D E F G J (by bk) (by bk) (by bk)
  have h33 : (EE G J U V) ∧ (EA E G J Q U V) ∧ (EA E J G Q V U) := «proposition:04» E G Q U J V (by bk) (by bk) (by bk)
  obtain ⟨W, h39⟩ := «proposition:03» G H G J U V (by bk) (by bk)
  have h45 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl (show H = H by bk))) (by bk)
  have h46 : EA A B C G E H := «lemma:equalangleshelper» A B C D E H G H (by bk) (by bk) h45
  have h47 : NC G E H := «lemma:equalanglesNC» A B C G E H h46
  have h50 : RA U V W := «lemma:ray4» U W V (Or.inl (show BE U W V by bk)) (by bk)
  have h53 : NC U Q V := «lemma:equalanglesNC» G E J U Q V (by bk)
  have h55 : RA U Q Q := «lemma:ray4» U Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h58 : NE G E := by
    intro h56
    have h57 : CO G H E := Or.inr (Or.inl h56)
    exact nc_co_false (show NC G H E by bk) h57
  have h59 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl (show E = E by bk))) h58
  have h60 : EA E G J Q U W := «lemma:equalangleshelper» E G J Q U V Q W (by bk) h55 h50
  have h62 : RA G J H := «lemma:ray4» G H J (Or.inl (show BE G H J by bk)) (by bk)
  have h63 : EA Q U W E G H := «lemma:equalangleshelper» Q U W E G J E H (by bk) h59 h62
  have h65 : NC Q U W := «lemma:equalanglesNC» E G H Q U W (by bk)
  have h70 : NC W U Q := by
    have hf : (CO W U Q) → False := by
      intro h68
      exact nc_co_false (show NC U W Q by bk) (show CO U W Q by bk)
    exact nc_of_not_co hf
  have h77 : EA E G H W U Q := «lemma:equalanglestransitive» E G H Q U W W U Q (by bk) (by bk)
  have h79 : EA H G E W U Q := «lemma:equalanglestransitive» H G E E G H W U Q (by bk) h77
  have h80 : (EE H E W Q) ∧ (EA G H E U W Q) ∧ (EA G E H U Q W) := «proposition:04» G H U W E Q (by bk) (by bk) h79
  have h83 : EA A B C U Q W := «lemma:equalanglestransitive» A B C G E H U Q W (by bk) (by bk)
  have h88 : NE Q W := by
    intro h85
    have h86 : CO Q U W := Or.inr (Or.inl h85)
    exact nc_co_false h70 (show CO W U Q by bk)
  have h89 : RA Q W W := «lemma:ray4» Q W W (Or.inr (Or.inl (show W = W by bk))) h88
  have h90 : RA Q U P := «lemma:ray5» Q P U (by bk)
  have h91 : EA A B C P Q W := «lemma:equalangleshelper» A B C U Q W P W h83 h90 h89
  have h95 : AO A B C P Q R := ⟨U, W, V, (show BE U W V by bk), (show RA Q P U by bk), (show RA Q R V by bk), h91⟩
  exact h95

end Euclid
