import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_8_2
import EuclidLean.L_III_16C
import EuclidLean.L_III_17
import EuclidLean.L_III_18
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthannotequal
import EuclidLean.L_lessthantransitive
import EuclidLean.L_outsidesecant
import EuclidLean.L_rightangleNC
import EuclidLean.L_trichotomy2
import EuclidLean.Prop01
import EuclidLean.Prop08
import EuclidLean.Prop20
import EuclidLean.Prop46
import EuclidLean.Prop48A
import EuclidLean.PropIII_36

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
  have h21 : NE A C := («lemma:betweennotequal» A C D h5).2.1
  have h22 : NE C D := («lemma:betweennotequal» A C D h5).1
  have h23 : NE A D := («lemma:betweennotequal» A C D h5).2.2
  have h24 : NE D A := «lemma:inequalitysymmetric» A D h23
  have h25 : NE D C := «lemma:inequalitysymmetric» C D h22
  have h26 : CO A C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h27 : LT P Q F D := «lemma:outsidesecant» J F P Q A C D h1 h14 h2 h3 h21 h26 h24 h25 h20
  obtain ⟨x, h28⟩ := id h27
  have h29 : BE F x D := h28.1
  have h30 : EE F x P Q := h28.2
  have h31 : OC D J := ⟨x, F, P, Q, h1, h29, h30⟩
  obtain ⟨E, h32⟩ := «lemma:III.17» J F P Q D h1 h31
  obtain ⟨K, L, M, N, h33⟩ := id h32
  have h34 : ON E J := h33.2.1
  have h35 : NE D E := h33.2.2.2.2.2
  have h36 : EE F E P Q := «axiom:circle-center-radius» J F P Q E h1 h34
  obtain ⟨z, h37⟩ := «proposition:01» D E h35
  have h38 : TR D E z := h37.2
  have h39 : NC D E z := h38
  obtain ⟨k, l, h40⟩ := «proposition:46» D E z h35 h39
  have h41 : SQ D E k l := h40.1
  have h42 : EE D E D E := «cn:congruencereflexive» D E
  have h43 : EF a b c d D E k l := «proposition:III.36» J F P Q A C D E a b c d D E k l h1 h2 h3 h5 h32 h6 h7 h8 h41 h42
  have h44 : EF D E k l a b c d := «axiom:EFsymmetric» a b c d D E k l h43
  have h45 : EF D E k l e f g h := «axiom:EFtransitive» D E k l a b c d e f g h h44 h11
  have h46 : EE D E e f := «proposition:48A» D E k l e f g h h41 h9 h45
  have h47 : EE e f D B := h10
  have h48 : EE D E D B := «lemma:congruencetransitive» D E e f D B h46 h47
  have h49 : PA F E D E E := «lemma:III.18» J F P Q D E E h1 h32
  obtain ⟨R, h50⟩ := id h49
  have h51 : CO D E R := h50.2.2.1
  have h52 : RR R E F := h50.2.2.2
  have h53 : CO E D R := («lemma:collinearorder» D E R h51).1
  have h54 : CO R E D := («lemma:collinearorder» E D R h53).2.2.1
  have h55 : NC R E F := «lemma:rightangleNC» R E F h52
  have h56 : NE R E := («lemma:NCdistinct» R E F h55).1
  have h57 : NE E D := «lemma:inequalitysymmetric» D E h35
  have h58 : RR D E F := «lemma:collinearright» R E F D h52 h54 h35
  have h59 : RR F E D := «lemma:8.2» D E F h58
  have h60 : NC F E D := «lemma:rightangleNC» F E D h59
  have h61 : NC E F D := («lemma:NCorder» F E D h60).1
  have h62 : TR E F D := h61
  have h63 : (NE P Q) ∧ (NE F D) := «lemma:lessthannotequal» P Q F D h27
  have h64 : NE F D := h63.2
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
    have h74 : BE F E y := h73.1
    have h75 : EE E y E D := h73.2.1
    have h76 : LT F D F y := h73.2.2
    have h77 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h15
    have h78 : EE F E F B := «lemma:congruencetransitive» F E P Q F B h36 h77
    have h79 : EE E D D B := («lemma:congruenceflip» D E D B h48).2.1
    have h80 : EE D B B D := «cn:equalityreverse» D B
    have h81 : EE E D B D := «lemma:congruencetransitive» E D D B B D h79 h80
    have h82 : EE E y B D := «lemma:congruencetransitive» E y E D B D h75 h81
    have h83 : EE F y F D := «cn:sumofparts» F E F B y D h78 h82 h74 h71
    have h84 : LT F D F D := «lemma:lessthancongruence» F D F y F D h76 h83
    have h85 : ¬(LT F D F D) := «lemma:trichotomy2» F D F D h84
    exact h85 h84
  have h94 : ¬(BE F D B) := by
    intro h87
    have h88 : EE F D F D := «cn:congruencereflexive» F D
    have h89 : LT F D F B := ⟨D, h87, h88⟩
    have h90 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h15
    have h91 : LT F B F D := «lemma:lessthancongruence2» P Q F D F B h27 h90
    have h92 : LT F B F B := «lemma:lessthantransitive» F B F D F B h91 h89
    have h93 : ¬(LT F B F B) := «lemma:trichotomy2» F B F B h92
    exact h93 h92
  have h107 : ¬(BE B F D) := by
    intro h95
    have h96 : BE D F B := «axiom:betweennesssymmetry» B F D h95
    have h97 : EE D F D F := «cn:congruencereflexive» D F
    have h98 : LT D F D B := ⟨F, h96, h97⟩
    have h99 : (LT F E F D) ∧ (LT E D F D) := «lemma:legsmallerhypotenuse» F E D h59
    have h100 : LT E D F D := h99.2
    have h101 : EE F D D F := «cn:equalityreverse» F D
    have h102 : LT E D D F := «lemma:lessthancongruence» E D F D D F h100 h101
    have h103 : LT E D D B := «lemma:lessthantransitive» E D D F D B h102 h98
    have h104 : EE E D D B := («lemma:congruenceflip» D E D B h48).2.1
    have h105 : LT D B D B := «lemma:lessthancongruence2» E D D B D B h103 h104
    have h106 : ¬(LT D B D B) := «lemma:trichotomy2» D B D B h105
    exact h106 h105
  have h108 : NC F B D := ⟨h16, h64, h70, h86, h94, h107⟩
  have h109 : NC B F D := («lemma:NCorder» F B D h108).1
  have h110 : TR B F D := h109
  have h111 : EE P Q F B := «lemma:congruencesymmetric» F B P Q h15
  have h112 : EE F E F B := «lemma:congruencetransitive» F E P Q F B h36 h111
  have h113 : EE E F B F := («lemma:congruenceflip» F E F B h112).1
  have h114 : EE E D D B := («lemma:congruenceflip» D E D B h48).2.1
  have h115 : EE D B B D := «cn:equalityreverse» D B
  have h116 : EE E D B D := «lemma:congruencetransitive» E D D B B D h114 h115
  have h117 : EE F D F D := «cn:congruencereflexive» F D
  have h118 : (EA F E D F B D) ∧ (EA D F E D F B) ∧ (EA E D F B D F) := «proposition:08» E F D B F D h62 h110 h113 h116 h117
  have h119 : EA F E D F B D := h118.1
  have h120 : EA F B D F E D := «lemma:equalanglessymmetric» F E D F B D h119
  have h121 : RR F B D := «lemma:equaltorightisright» F E D F B D h59 h120
  have h122 : RR D B F := «lemma:8.2» F B D h121
  have h123 : NE D B := «lemma:inequalitysymmetric» B D h70
  obtain ⟨Z, h124⟩ := «lemma:extension» D B B D h123 h70
  have h125 : BE D B Z := h124.1
  have h126 : TA D Z J B := «lemma:III.16C» J F P Q B D Z h1 h4 h125 h122
  obtain ⟨U, V, W, X, h127⟩ := id h126
  have h128 : BE D B X := h127.2.2.1
  have h129 : ¬(LC D X J) := h127.2.2.2.1
  have h130 : CO D B X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h128))))
  have h131 : TA D B J B := ⟨F, P, Q, X, h1, h4, h128, h129, h130, h123⟩
  exact h131

end Euclid
