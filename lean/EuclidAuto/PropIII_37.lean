import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_8_2
import EuclidAuto.L_III_16C
import EuclidAuto.L_III_17
import EuclidAuto.L_III_18
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_legsmallerhypotenuse
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthannotequal
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_outsidesecant
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop01
import EuclidAuto.Prop08
import EuclidAuto.Prop20
import EuclidAuto.Prop46
import EuclidAuto.Prop48A
import EuclidAuto.PropIII_36
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.37» (J F P Q A C B D a b c d e f g h : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON C J) (h4 : ON B J) (h5 : BE A C D) (h6 : RE a b c d) (h7 : EE a b A D) (h8 : EE b c D C) (h9 : SQ e f g h) (h10 : EE e f D B) (h11 : EF a b c d e f g h) :
    TA D B J B := by
  have h12 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h13 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h14 : NE P Q := «axiom:nocollapse» F A P Q h13 h12
  have h15 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h4
  have h16 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h4
  have h20 : ¬(BE A D C) := by
    intro h17
    have h18 : BE D C D := «lemma:3.6a» A D C D h17 h5
    have h19 : ¬(BE D C D) := «axiom:betweennessidentity» D C
    exact h19 h18
  have h26 : CO A C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h27 : LT P Q F D := «lemma:outsidesecant» J F P Q A C D h1 h14 h2 h3 (by bk) h26 (by bk) (by bk) h20
  obtain ⟨x, h28⟩ := id h27
  have h31 : OC D J := ⟨x, F, P, Q, h1, (show BE F x D by bk), (show EE F x P Q by bk)⟩
  obtain ⟨E, h32⟩ := «lemma:III.17» J F P Q D h1 h31
  obtain ⟨K, L, M, N, h33⟩ := id h32
  have h36 : EE F E P Q := «axiom:circle-center-radius» J F P Q E h1 (by bk)
  obtain ⟨z, h37⟩ := «proposition:01» D E (by bk)
  have h39 : NC D E z := (show TR D E z by bk)
  obtain ⟨k, l, h40⟩ := «proposition:46» D E z (by bk) h39
  have h43 : EF a b c d D E k l := «proposition:III.36» J F P Q A C D E a b c d D E k l h1 h2 h3 h5 h32 h6 h7 h8 (by bk) (by bk)
  have h44 : EF D E k l a b c d := «axiom:EFsymmetric» a b c d D E k l h43
  have h45 : EF D E k l e f g h := «axiom:EFtransitive» D E k l a b c d e f g h h44 h11
  have h46 : EE D E e f := «proposition:48A» D E k l e f g h (by bk) h9 h45
  have h48 : EE D E D B := «lemma:congruencetransitive» D E e f D B h46 (by bk)
  have h49 : PA F E D E E := «lemma:III.18» J F P Q D E E h1 h32
  obtain ⟨R, h50⟩ := id h49
  have h55 : NC R E F := «lemma:rightangleNC» R E F (by bk)
  have h58 : RR D E F := «lemma:collinearright» R E F D (by bk) (by bk) (by bk)
  have h59 : RR F E D := «lemma:8.2» D E F h58
  have h60 : NC F E D := «lemma:rightangleNC» F E D h59
  have h62 : TR E F D := (show NC E F D by bk)
  have h63 : (NE P Q) ∧ (NE F D) := «lemma:lessthannotequal» P Q F D h27
  have h69 : ¬(B = D) := by
    intro h65
    have h66 : EE F D P Q := by subst h65; exact h15
    have h67 : LT P Q P Q := «lemma:lessthancongruence» P Q F D P Q h27 h66
    have h68 : ¬(LT P Q P Q) := «lemma:trichotomy2» P Q P Q h67
    exact h68 h67
  have h70 : NE B D := h69
  have h86 : ¬(BE F B D) := by
    intro h71
    have h72 : TG F E E D F D := «proposition:20» E F D h62
    obtain ⟨y, h73⟩ := id h72
    have h78 : EE F E F B := «lemma:congruencetransitive» F E P Q F B h36 (by bk)
    have h80 : EE D B B D := «cn:equalityreverse» D B
    have h81 : EE E D B D := «lemma:congruencetransitive» E D D B B D (by bk) h80
    have h82 : EE E y B D := «lemma:congruencetransitive» E y E D B D (by bk) h81
    have h83 : EE F y F D := «cn:sumofparts» F E F B y D h78 h82 (by bk) h71
    have h84 : LT F D F D := «lemma:lessthancongruence» F D F y F D (by bk) h83
    have h85 : ¬(LT F D F D) := «lemma:trichotomy2» F D F D h84
    exact h85 h84
  have h94 : ¬(BE F D B) := by
    intro h87
    have h89 : LT F D F B := ⟨D, h87, (show EE F D F D by bk)⟩
    have h91 : LT F B F D := «lemma:lessthancongruence2» P Q F D F B h27 (by bk)
    have h92 : LT F B F B := «lemma:lessthantransitive» F B F D F B h91 h89
    have h93 : ¬(LT F B F B) := «lemma:trichotomy2» F B F B h92
    exact h93 h92
  have h107 : ¬(BE B F D) := by
    intro h95
    have h98 : LT D F D B := ⟨F, (show BE D F B by bk), (show EE D F D F by bk)⟩
    have h99 : (LT F E F D) ∧ (LT E D F D) := «lemma:legsmallerhypotenuse» F E D h59
    have h101 : EE F D D F := «cn:equalityreverse» F D
    have h102 : LT E D D F := «lemma:lessthancongruence» E D F D D F (by bk) h101
    have h103 : LT E D D B := «lemma:lessthantransitive» E D D F D B h102 h98
    have h105 : LT D B D B := «lemma:lessthancongruence2» E D D B D B h103 (by bk)
    have h106 : ¬(LT D B D B) := «lemma:trichotomy2» D B D B h105
    exact h106 h105
  have h108 : NC F B D := ⟨h16, (show NE F D by bk), h70, h86, h94, h107⟩
  have h110 : TR B F D := (show NC B F D by bk)
  have h112 : EE F E F B := «lemma:congruencetransitive» F E P Q F B h36 (by bk)
  have h115 : EE D B B D := «cn:equalityreverse» D B
  have h116 : EE E D B D := «lemma:congruencetransitive» E D D B B D (by bk) h115
  have h118 : (EA F E D F B D) ∧ (EA D F E D F B) ∧ (EA E D F B D F) := «proposition:08» E F D B F D h62 h110 (by bk) h116 (by bk)
  have h121 : RR F B D := «lemma:equaltorightisright» F E D F B D h59 (by bk)
  have h122 : RR D B F := «lemma:8.2» F B D h121
  obtain ⟨Z, h124⟩ := «lemma:extension» D B B D (by bk) h70
  have h126 : TA D Z J B := «lemma:III.16C» J F P Q B D Z h1 h4 (by bk) h122
  obtain ⟨U, V, W, X, h127⟩ := id h126
  have h130 : CO D B X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D B X by bk)))))
  have h131 : TA D B J B := ⟨F, P, Q, X, h1, h4, (show BE D B X by bk), (show ¬(LC D X J) by bk), h130, (show NE D B by bk)⟩
  exact h131

end Euclid
