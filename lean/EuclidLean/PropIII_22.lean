import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCorder
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_angleaddition
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop13
import EuclidLean.Prop32
import EuclidLean.PropIII_21

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.22» (J F P Q A B C D : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : CR A C B D) (h7 : NE A B) (h8 : NE B C) :
    RT A B C A D C := by
  obtain ⟨M, h9⟩ := id h6
  have h10 : BE A M C := h9.1
  have h11 : BE B M D := h9.2
  have h12 : NE A C := («lemma:betweennotequal» A M C h10).2.2
  have h13 : NE B D := («lemma:betweennotequal» B M D h11).2.2
  have h14 : NE A M := («lemma:betweennotequal» A M C h10).2.1
  have h15 : NE M C := («lemma:betweennotequal» A M C h10).1
  have h16 : NE M A := «lemma:inequalitysymmetric» A M h14
  have h17 : NE B A := «lemma:inequalitysymmetric» A B h7
  have h18 : NE C B := «lemma:inequalitysymmetric» B C h8
  have h19 : NE C A := «lemma:inequalitysymmetric» A C h12
  have h20 : NE D B := «lemma:inequalitysymmetric» B D h13
  have h21 : NE F A := «lemma:centernotoncircle» J F P Q A h1 h2
  have h22 : NE F B := «lemma:centernotoncircle» J F P Q B h1 h3
  have h23 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h4
  have h24 : NE A F := «lemma:inequalitysymmetric» F A h21
  have h25 : NE C F := «lemma:inequalitysymmetric» F C h23
  have h26 : EE F A F B := «lemma:radiiequal» J F P Q A B h1 h2 h3
  have h27 : EE F A F C := «lemma:radiiequal» J F P Q A C h1 h2 h4
  have h28 : EE F A F D := «lemma:radiiequal» J F P Q A D h1 h2 h5
  have h29 : EE F C F B := «lemma:radiiequal» J F P Q C B h1 h4 h3
  have h30 : EE F C F A := «lemma:radiiequal» J F P Q C A h1 h4 h2
  have h31 : EE F C F D := «lemma:radiiequal» J F P Q C D h1 h4 h5
  have h32 : NC A B C := «lemma:circleNC» F A B C h26 h27 h24 h7 h12 h8
  have h33 : CO A M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h42 : NE C D := by
    intro h34
    have h35 : BE B M C := by subst h34; exact h11
    have h36 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))
    have h37 : CO M C B := («lemma:collinearorder» B M C h36).2.1
    have h38 : CO M C A := («lemma:collinearorder» A M C h33).2.1
    have h39 : CO C B A := «lemma:collinear4» M C B A h37 h38 h15
    have h40 : CO A B C := («lemma:collinearorder» C B A h39).2.2.2.2
    have h41 : NC A B C := h32
    exact nc_co_false h41 h40
  have h51 : NE D A := by
    intro h43
    have h44 : A = D := «lemma:equalitysymmetric» D A h43
    have h45 : BE B M A := by subst h43; exact h11
    have h46 : CO B M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))
    have h47 : CO M A B := («lemma:collinearorder» B M A h46).2.1
    have h48 : CO M A C := («lemma:collinearorder» A M C h33).1
    have h49 : CO A B C := «lemma:collinear4» M A B C h47 h48 h16
    have h50 : NC A B C := h32
    exact nc_co_false h50 h49
  have h52 : NE A D := «lemma:inequalitysymmetric» D A h51
  have h53 : NE D C := «lemma:inequalitysymmetric» C D h42
  have h54 : NC C B D := «lemma:circleNC» F C B D h29 h31 h25 h18 h42 h13
  have h55 : NC C B A := «lemma:circleNC» F C B A h29 h30 h25 h18 h19 h17
  have h56 : NC A B D := «lemma:circleNC» F A B D h26 h28 h24 h7 h52 h13
  have h57 : B = B := «cn:equalityreflexive» B
  have h58 : CO C B B := Or.inr (Or.inr (Or.inl h57))
  have h59 : SS D D C B := «lemma:samesidereflexive» C B D h54
  have h60 : (BE B M D) ∨ (D = M) ∨ (BE B D M) := Or.inl h11
  have h61 : RA B D M := «lemma:ray4» B M D (Or.inl h11) h13
  have h62 : SS D M C B := «lemma:sameside2» D D C B B M h59 h58 h61
  have h63 : C = C := «cn:equalityreflexive» C
  have h64 : CO C C B := Or.inl h63
  have h65 : SS A A C B := «lemma:samesidereflexive» C B A h55
  have h66 : BE C M A := «axiom:betweennesssymmetry» A M C h10
  have h67 : (BE C M A) ∨ (A = M) ∨ (BE C A M) := Or.inl h66
  have h68 : RA C A M := «lemma:ray4» C M A (Or.inl h66) h19
  have h69 : SS A M C B := «lemma:sameside2» A A C B C M h65 h64 h68
  have h70 : SS M D C B := («lemma:samesidesymmetric» D M C B h62).1
  have h71 : SS A D C B := «lemma:samesidetransitive» A M C B D h69 h70
  have h72 : A = A := «cn:equalityreflexive» A
  have h73 : CO A A B := Or.inl h72
  have h74 : SS C C A B := «lemma:samesidereflexive» A B C h32
  have h75 : (BE A M C) ∨ (C = M) ∨ (BE A C M) := Or.inl h10
  have h76 : RA A C M := «lemma:ray4» A M C (Or.inl h10) h12
  have h77 : SS C M A B := «lemma:sameside2» C C A B A M h74 h73 h76
  have h78 : CO A B B := Or.inr (Or.inr (Or.inl h57))
  have h79 : SS D D A B := «lemma:samesidereflexive» A B D h56
  have h80 : SS D M A B := «lemma:sameside2» D D A B B M h79 h78 h61
  have h81 : SS M D A B := («lemma:samesidesymmetric» D M A B h80).1
  have h82 : SS C D A B := «lemma:samesidetransitive» C M A B D h77 h81
  have h83 : EA C A B C D B := «proposition:III.21» J F P Q A C B D h1 h2 h4 h3 h5 h71
  have h84 : EA A C B A D B := «proposition:III.21» J F P Q C A B D h1 h4 h2 h3 h5 h82
  have h85 : NC A D B := («lemma:NCorder» A B D h56).2.2.2.1
  have h86 : EA A D B A D B := «lemma:equalanglesreflexive» A D B h85
  have h87 : D = D := «cn:equalityreflexive» D
  have h88 : (BE D A A) ∨ (A = A) ∨ (BE D A A) := Or.inr (Or.inl h72)
  have h89 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl h72)) h51
  have h90 : BE D M B := «axiom:betweennesssymmetry» B M D h11
  have h91 : (BE D M B) ∨ (B = M) ∨ (BE D B M) := Or.inl h90
  have h92 : RA D B M := «lemma:ray4» D M B (Or.inl h90) h20
  have h93 : EA A D B A D M := «lemma:equalangleshelper» A D B A D B A M h86 h89 h92
  have h94 : NC B D C := («lemma:NCorder» C B D h54).2.1
  have h95 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h94
  have h96 : (BE D C C) ∨ (C = C) ∨ (BE D C C) := Or.inr (Or.inl h63)
  have h97 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h63)) h53
  have h98 : EA B D C M D C := «lemma:equalangleshelper» B D C B D C M C h95 h92 h97
  have h99 : AS A D B B D C A D C := ⟨M, h93, h98, h10⟩
  have h100 : EA A D B A C B := «lemma:equalanglessymmetric» A C B A D B h84
  have h101 : EA C D B C A B := «lemma:equalanglessymmetric» C A B C D B h83
  have h102 : EA B D C C D B := «lemma:ABCequalsCBA» B D C h94
  have h103 : EA B D C C A B := «lemma:equalanglestransitive» B D C C D B C A B h102 h101
  have h104 : AS A C B C A B A D C := «lemma:anglesumrespectscongruence» A D B B D C A D C A C B C A B h99 h100 h103
  have h105 : AS C A B A C B A D C := («lemma:anglesumcommutative» A C B C A B A D C h104).2
  obtain ⟨G, h106⟩ := «lemma:extension» C B C B h18 h18
  have h107 : BE C B G := h106.1
  have h108 : NC A C B := («lemma:NCorder» C B A h55).2.2.1
  have h109 : TR A C B := h108
  have h110 : AS B A C A C B A B G := «proposition:32» A C B G h109 h107
  have h111 : NC C A B := («lemma:NCorder» A C B h108).1
  have h112 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h111
  have h113 : EA B A C C A B := «lemma:equalanglessymmetric» C A B B A C h112
  have h114 : EA A C B A C B := «lemma:equalanglesreflexive» A C B h108
  have h115 : EA A B G A D C := «lemma:angleaddition» B A C A C B A B G C A B A C B A D C h110 h113 h114 h105
  have h116 : BE G B C := «axiom:betweennesssymmetry» C B G h107
  have h117 : RT C B A A B G := «proposition:13» G B C A h116 h32
  have h118 : RT A B G C B A := «lemma:RTsymmetric» C B A A B G h117
  have h119 : RT A D C C B A := «lemma:RTcongruence» A B G C B A A D C h118 h115
  have h120 : RT C B A A D C := «lemma:RTsymmetric» A D C C B A h119
  have h121 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h55
  have h122 : RT A B C A D C := «lemma:RTcongruence» C B A A D C A B C h120 h121
  exact h122

end Euclid
