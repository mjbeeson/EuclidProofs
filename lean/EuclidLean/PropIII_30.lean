import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_RTsymmetric
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_rightangleNC
import EuclidLean.L_supplements2
import EuclidLean.Prop04
import EuclidLean.Prop05
import EuclidLean.Prop10
import EuclidLean.Prop11B
import EuclidLean.PropIII_02
import EuclidLean.PropIII_22

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.30» (J G P Q A B K : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON K J) (h5 : NC A B K) :
    ∃ X U V, (ON X J) ∧ (SS X K A B) ∧ (ON U J) ∧ (OS U A X B) ∧ (ON V J) ∧ (OS V X B A) ∧ (ES A U X X V B) := by
  have h6 : NE A B := («lemma:NCdistinct» A B K h5).1
  obtain ⟨C, h7⟩ := «proposition:10» A B h6
  have h8 : BE A C B := h7.1
  have h9 : EE C A C B := h7.2
  have h10 : IC C J := «proposition:III.02» J G P Q A B C h1 h2 h3 h8
  obtain ⟨T, h11⟩ := «proposition:11B» A C B K h8 h5
  have h12 : RR A C T := h11.1
  have h13 : OS T A B K := h11.2
  have h14 : NC A C T := «lemma:rightangleNC» A C T h12
  have h15 : NE C T := («lemma:NCdistinct» A C T h14).2.1
  have h16 : NE T C := «lemma:inequalitysymmetric» C T h15
  obtain ⟨x, X, h17⟩ := «postulate:line-circle» J G P Q C T h1 h10 h16
  have h18 : BE T C X := h17.2.1
  have h19 : ON X J := h17.2.2.2.1
  obtain ⟨v, h20⟩ := id h13
  have h21 : BE T v K := h20.1
  have h22 : CO A B v := h20.2.1
  have h23 : NC A B T := h20.2.2
  have h24 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h25 : CO A B C := («lemma:collinearorder» A C B h24).2.2.2.1
  have h26 : OS T A B X := ⟨C, h18, h25, h23⟩
  have h27 : OS X A B T := «lemma:oppositesidesymmetric» T A B X h26
  obtain ⟨w, h28⟩ := id h27
  have h29 : NC A B X := h28.2.2
  have h30 : BE X C T := «axiom:betweennesssymmetry» T C X h18
  have h31 : BE K v T := «axiom:betweennesssymmetry» T v K h21
  have h32 : SS X K A B := ⟨T, C, v, h25, h22, h30, h31, h29, h5⟩
  have h33 : NE C B := («lemma:betweennotequal» A C B h8).1
  have h34 : NE B C := «lemma:inequalitysymmetric» C B h33
  have h35 : RR B C T := «lemma:collinearright» A C T B h12 h24 h34
  have h36 : RR T C A := «lemma:8.2» A C T h12
  have h37 : RR T C B := «lemma:8.2» B C T h35
  have h38 : CO T C X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h18))))
  have h39 : NE X C := («lemma:betweennotequal» X C T h30).2.1
  have h40 : RR X C A := «lemma:collinearright» T C A X h36 h38 h39
  have h41 : RR X C B := «lemma:collinearright» T C B X h37 h38 h39
  have h42 : RR A C X := «lemma:8.2» X C A h40
  have h43 : RR B C X := «lemma:8.2» X C B h41
  have h44 : EA A C X B C X := «lemma:Euclid4» A C X B C X h42 h43
  have h45 : EE C X C X := «cn:congruencereflexive» C X
  have h46 : EE A X B X := («proposition:04» C A C B X X h9 h45 h44).1
  have h47 : EE X A X B := («lemma:congruenceflip» A X B X h46).1
  have h48 : NC X A B := («lemma:NCorder» A B X h29).2.2.1
  have h49 : TR X A B := h48
  have h50 : IS X A B := ⟨h49, h47⟩
  have h51 : EA X A B X B A := «proposition:05» X A B h50
  have h52 : NE A X := («lemma:NCdistinct» A B X h29).2.2.1
  obtain ⟨N, h53⟩ := «proposition:10» A X h52
  have h54 : BE A N X := h53.1
  have h55 : IC N J := «proposition:III.02» J G P Q A X N h1 h2 h19 h54
  have h56 : NC A X B := («lemma:NCorder» X A B h48).1
  have h57 : A = A := «cn:equalityreflexive» A
  have h58 : CO A X A := Or.inr (Or.inl h57)
  have h59 : CO A N X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
  have h60 : CO A X N := («lemma:collinearorder» A N X h59).2.2.2.1
  have h61 : NE A N := («lemma:betweennotequal» A N X h54).2.1
  have h62 : NC A N B := «lemma:NChelper» A X B A N h56 h58 h60 h61
  have h63 : NE N B := («lemma:NCdistinct» A N B h62).2.1
  have h64 : NE B N := «lemma:inequalitysymmetric» N B h63
  obtain ⟨y, U, h65⟩ := «postulate:line-circle» J G P Q N B h1 h55 h64
  have h66 : BE B N U := h65.2.1
  have h67 : ON U J := h65.2.2.2.1
  have h68 : OS B A X U := ⟨N, h66, h60, h56⟩
  have h69 : OS U A X B := «lemma:oppositesidesymmetric» B A X U h68
  obtain ⟨z, h70⟩ := id h69
  have h71 : NC A X U := h70.2.2
  have h72 : NE A U := («lemma:NCdistinct» A X U h71).2.2.1
  have h73 : NE U X := («lemma:NCdistinct» A X U h71).2.2.2.2.1
  have h74 : BE U N B := «axiom:betweennesssymmetry» B N U h66
  have h75 : CR A X U B := ⟨N, h54, h74⟩
  have h76 : RT A U X A B X := «proposition:III.22» J G P Q A U X B h1 h2 h67 h19 h3 h75 h72 h73
  have h77 : NE X B := («lemma:NCdistinct» A X B h56).2.1
  obtain ⟨O, h78⟩ := «proposition:10» X B h77
  have h79 : BE X O B := h78.1
  have h80 : IC O J := «proposition:III.02» J G P Q X B O h1 h19 h3 h79
  have h81 : NC X B A := («lemma:NCorder» A X B h56).2.1
  have h82 : X = X := «cn:equalityreflexive» X
  have h83 : CO X B X := Or.inr (Or.inl h82)
  have h84 : CO X O B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h79))))
  have h85 : CO X B O := («lemma:collinearorder» X O B h84).2.2.2.1
  have h86 : NE X O := («lemma:betweennotequal» X O B h79).2.1
  have h87 : NC X O A := «lemma:NChelper» X B A X O h81 h83 h85 h86
  have h88 : NE O A := («lemma:NCdistinct» X O A h87).2.1
  have h89 : NE A O := «lemma:inequalitysymmetric» O A h88
  obtain ⟨r, V, h90⟩ := «postulate:line-circle» J G P Q O A h1 h80 h89
  have h91 : BE A O V := h90.2.1
  have h92 : ON V J := h90.2.2.2.1
  have h93 : OS A X B V := ⟨O, h91, h85, h81⟩
  have h94 : OS V X B A := «lemma:oppositesidesymmetric» A X B V h93
  obtain ⟨s, h95⟩ := id h94
  have h96 : NC X B V := h95.2.2
  have h97 : NE X V := («lemma:NCdistinct» X B V h96).2.2.1
  have h98 : NE V B := («lemma:NCdistinct» X B V h96).2.2.2.2.1
  have h99 : BE V O A := «axiom:betweennesssymmetry» A O V h91
  have h100 : CR X B V A := ⟨O, h79, h99⟩
  have h101 : RT X V B X A B := «proposition:III.22» J G P Q X V B A h1 h19 h92 h3 h2 h100 h97 h98
  have h102 : NC A B X := («lemma:NCorder» X A B h48).2.1
  have h103 : EA A B X X B A := «lemma:ABCequalsCBA» A B X h102
  have h104 : EA X B A X A B := «lemma:equalanglessymmetric» X A B X B A h51
  have h105 : EA A B X X A B := «lemma:equalanglestransitive» A B X X B A X A B h103 h104
  have h106 : RT A B X A U X := «lemma:RTsymmetric» A U X A B X h76
  have h107 : RT X A B X V B := «lemma:RTsymmetric» X V B X A B h101
  have h108 : EA A U X X V B := («lemma:supplements2» A B X A U X X A B X V B h106 h105 h107).1
  have h109 : EE P Q P Q := «cn:congruencereflexive» P Q
  have h110 : EE A X X B := («lemma:congruenceflip» X A X B h47).2.1
  have h111 : ES A U X X V B := ⟨J, G, P, Q, J, G, P, Q, h1, h2, h67, h19, h1, h19, h92, h3, h109, h110, h108⟩
  have h112 : (ON X J) ∧ (SS X K A B) ∧ (ON U J) ∧ (OS U A X B) ∧ (ON V J) ∧ (OS V X B A) ∧ (ES A U X X V B) := ⟨h19, h32, h67, h69, h92, h94, h111⟩
  exact ⟨X, U, V, h112⟩

end Euclid
