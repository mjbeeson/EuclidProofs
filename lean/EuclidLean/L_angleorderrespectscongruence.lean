import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_angledistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_raystrict
import EuclidLean.Prop03
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderrespectscongruence» (A B C D E F P Q R : 𝕄) (h1 : AO A B C D E F) (h2 : EA P Q R D E F) :
    AO A B C P Q R := by
  obtain ⟨G, H, J, h3⟩ := id h1
  have h4 : BE G H J := h3.1
  have h5 : RA E D G := h3.2.1
  have h6 : RA E F J := h3.2.2.1
  have h7 : EA A B C D E H := h3.2.2.2
  have h8 : (NE P Q) ∧ (NE Q R) ∧ (NE P R) ∧ (NE D E) ∧ (NE E F) ∧ (NE D F) := «lemma:angledistinct» P Q R D E F h2
  have h9 : NE P Q := h8.1
  have h10 : NE Q R := h8.2.1
  have h11 : NE Q P := «lemma:inequalitysymmetric» P Q h9
  have h12 : (NE A B) ∧ (NE B C) ∧ (NE A C) ∧ (NE D E) ∧ (NE E H) ∧ (NE D H) := «lemma:angledistinct» A B C D E H h7
  have h13 : NE E G := «lemma:raystrict» E D G h5
  obtain ⟨U, h14⟩ := «lemma:layoff» Q P E G h11 h13
  have h15 : EE Q U E G := h14.2
  have h16 : NE E J := «lemma:raystrict» E F J h6
  obtain ⟨V, h17⟩ := «lemma:layoff» Q R E J h10 h16
  have h18 : EE Q V E J := h17.2
  have h19 : EE G H G H := «cn:congruencereflexive» G H
  have h20 : LT G H G J := ⟨H, h4, h19⟩
  have h21 : RA Q P U := h14.1
  have h22 : RA Q R V := h17.1
  have h23 : EA D E F P Q R := «lemma:equalanglessymmetric» P Q R D E F h2
  have h24 : EA D E F U Q V := «lemma:equalangleshelper» D E F P Q R U V h23 h21 h22
  have h25 : RA E D G := h3.2.1
  have h26 : RA E F J := h3.2.2.1
  have h27 : EA U Q V D E F := «lemma:equalanglessymmetric» D E F U Q V h24
  have h28 : EA U Q V G E J := «lemma:equalangleshelper» U Q V D E F G J h27 h25 h26
  have h29 : EA G E J U Q V := «lemma:equalanglessymmetric» U Q V G E J h28
  have h30 : EA G E J U Q V := h29
  have h31 : EE E G Q U := «lemma:congruencesymmetric» Q U E G h15
  have h32 : EE E J Q V := «lemma:congruencesymmetric» Q V E J h18
  have h33 : (EE G J U V) ∧ (EA E G J Q U V) ∧ (EA E J G Q V U) := «proposition:04» E G Q U J V h31 h32 h30
  have h34 : EE G J U V := h33.1
  have h35 : EA E G J Q U V := h33.2.1
  have h36 : EE U V G J := «lemma:congruencesymmetric» G J U V h34
  have h37 : LT G H G J := h20
  have h38 : NE G J := («lemma:betweennotequal» G H J h4).2.2
  obtain ⟨W, h39⟩ := «proposition:03» G H G J U V h37 h36
  have h40 : BE U W V := h39.1
  have h41 : EE U W G H := h39.2
  have h42 : RA E D G := h3.2.1
  have h43 : H = H := «cn:equalityreflexive» H
  have h44 : NE E H := h12.2.2.2.2.1
  have h45 : RA E H H := «lemma:ray4» E H H (Or.inr (Or.inl h43)) h44
  have h46 : EA A B C G E H := «lemma:equalangleshelper» A B C D E H G H h7 h42 h45
  have h47 : NC G E H := «lemma:equalanglesNC» A B C G E H h46
  have h48 : NC G H E := («lemma:NCorder» G E H h47).2.2.2.1
  have h49 : NE U V := («lemma:betweennotequal» U W V h40).2.2
  have h50 : RA U V W := «lemma:ray4» U W V (Or.inl h40) h49
  have h51 : Q = Q := «cn:equalityreflexive» Q
  have h52 : E = E := «cn:equalityreflexive» E
  have h53 : NC U Q V := «lemma:equalanglesNC» G E J U Q V h30
  have h54 : NE U Q := («lemma:NCdistinct» U Q V h53).1
  have h55 : RA U Q Q := «lemma:ray4» U Q Q (Or.inr (Or.inl h51)) h54
  have h58 : NE G E := by
    intro h56
    have h57 : CO G H E := Or.inr (Or.inl h56)
    exact nc_co_false h48 h57
  have h59 : RA G E E := «lemma:ray4» G E E (Or.inr (Or.inl h52)) h58
  have h60 : EA E G J Q U W := «lemma:equalangleshelper» E G J Q U V Q W h35 h55 h50
  have h61 : EA Q U W E G J := «lemma:equalanglessymmetric» E G J Q U W h60
  have h62 : RA G J H := «lemma:ray4» G H J (Or.inl h4) h38
  have h63 : EA Q U W E G H := «lemma:equalangleshelper» Q U W E G J E H h61 h59 h62
  have h64 : EA E G H Q U W := «lemma:equalanglessymmetric» Q U W E G H h63
  have h65 : NC Q U W := «lemma:equalanglesNC» E G H Q U W h64
  have h66 : NC U W Q := («lemma:NCorder» Q U W h65).2.1
  have h67 : NC H G E := («lemma:NCorder» G H E h48).1
  have h70 : NC W U Q := by
    have hf : (CO W U Q) → False := by
      intro h68
      have h69 : CO U W Q := («lemma:collinearorder» W U Q h68).1
      exact nc_co_false h66 h69
    exact nc_of_not_co hf
  have h71 : EE G H U W := «lemma:congruencesymmetric» U W G H h41
  have h72 : EE G E U Q := («lemma:congruenceflip» E G Q U h31).1
  have h73 : EA Q U W E G H := h63
  have h74 : EA E G H Q U W := «lemma:equalanglessymmetric» Q U W E G H h73
  have h75 : NC Q U W := h65
  have h76 : EA Q U W W U Q := «lemma:ABCequalsCBA» Q U W h75
  have h77 : EA E G H W U Q := «lemma:equalanglestransitive» E G H Q U W W U Q h74 h76
  have h78 : EA H G E E G H := «lemma:ABCequalsCBA» H G E h67
  have h79 : EA H G E W U Q := «lemma:equalanglestransitive» H G E E G H W U Q h78 h77
  have h80 : (EE H E W Q) ∧ (EA G H E U W Q) ∧ (EA G E H U Q W) := «proposition:04» G H U W E Q h71 h72 h79
  have h81 : EA G E H U Q W := h80.2.2
  have h82 : EA A B C G E H := h46
  have h83 : EA A B C U Q W := «lemma:equalanglestransitive» A B C G E H U Q W h82 h81
  have h84 : W = W := «cn:equalityreflexive» W
  have h88 : NE Q W := by
    intro h85
    have h86 : CO Q U W := Or.inr (Or.inl h85)
    have h87 : CO W U Q := («lemma:collinearorder» Q U W h86).2.2.2.2
    exact nc_co_false h70 h87
  have h89 : RA Q W W := «lemma:ray4» Q W W (Or.inr (Or.inl h84)) h88
  have h90 : RA Q U P := «lemma:ray5» Q P U h21
  have h91 : EA A B C P Q W := «lemma:equalangleshelper» A B C U Q W P W h83 h90 h89
  have h92 : RA Q P U := h14.1
  have h93 : RA Q R V := h17.1
  have h94 : BE U W V := h39.1
  have h95 : AO A B C P Q R := ⟨U, W, V, h94, h92, h93, h91⟩
  exact h95

end Euclid
