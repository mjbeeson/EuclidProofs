import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_8_3
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_EuclidOriginal
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_acuteplusright
import EuclidLean.L_anglesofrightareacute
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equaltorightisright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthanbetween
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop04
import EuclidLean.Prop08
import EuclidLean.Prop10
import EuclidLean.Prop11B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.3A» (J K P Q A B : 𝕄) (h1 : CI J K P Q) (h2 : ON A J) (h3 : ON B J) (h4 : NC A K B) :
    ∃ M X, (RR K A M) ∧ (RR K B M) ∧ (BE A X B) ∧ (BE K X M) ∧ (EA A M K B M K) ∧ (RR A X K) := by
  have h5 : NE A K := («lemma:NCdistinct» A K B h4).1
  have h6 : NE K A := «lemma:inequalitysymmetric» A K h5
  have h7 : NE K B := («lemma:NCdistinct» A K B h4).2.1
  have h8 : NE A B := («lemma:NCdistinct» A K B h4).2.2.1
  have h9 : NE B A := «lemma:inequalitysymmetric» A B h8
  have h10 : EE K A K B := «lemma:radiiequal» J K P Q A B h1 h2 h3
  have h11 : EE A K B K := («lemma:congruenceflip» K A K B h10).1
  obtain ⟨X, h12⟩ := «proposition:10» A B h8
  have h13 : BE A X B := h12.1
  have h14 : EE X A X B := h12.2
  have h15 : EE A X B X := («lemma:congruenceflip» X A X B h14).1
  have h16 : NC A B K := («lemma:NCorder» A K B h4).2.2.2.1
  have h17 : A = A := «cn:equalityreflexive» A
  have h18 : CO A B A := Or.inr (Or.inl h17)
  have h19 : CO A X B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  have h20 : CO A B X := («lemma:collinearorder» A X B h19).2.2.2.1
  have h21 : NE A X := («lemma:betweennotequal» A X B h13).2.1
  have h22 : NC A X K := «lemma:NChelper» A B K A X h16 h18 h20 h21
  have h23 : NE X K := («lemma:NCdistinct» A X K h22).2.1
  have h24 : RR A X K := ⟨B, h13, h15, h11, h23⟩
  have h25 : (AC X A K) ∧ (AC X K A) ∧ (AC K A X) ∧ (AC A K X) := «lemma:anglesofrightareacute» A X K h24
  have h26 : AC A K X := h25.2.2.2
  obtain ⟨a, h27⟩ := «lemma:extension» K A K A h6 h6
  have h28 : BE K A a := h27.1
  obtain ⟨b, h29⟩ := «lemma:extension» B A B A h9 h9
  have h30 : BE B A b := h29.1
  have h31 : CO K A A := Or.inr (Or.inr (Or.inl h17))
  have h32 : NC K A B := («lemma:NCorder» A K B h4).1
  have h33 : OS B K A b := ⟨A, h30, h31, h32⟩
  have h34 : OS b K A B := «lemma:oppositesidesymmetric» B K A b h33
  obtain ⟨c, h35⟩ := id h34
  have h36 : NC K A b := h35.2.2
  have h37 : K = K := «cn:equalityreflexive» K
  have h38 : CO K A K := Or.inr (Or.inl h37)
  have h39 : CO K A a := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))
  have h40 : NE K a := («lemma:betweennotequal» K A a h28).2.2
  have h41 : NC K a b := «lemma:NChelper» K A b K a h36 h38 h39 h40
  obtain ⟨t, h42⟩ := «proposition:11B» K A a b h28 h41
  have h43 : RR K A t := h42.1
  have h44 : OS t K a b := h42.2
  obtain ⟨u, h45⟩ := id h44
  have h46 : BE t u b := h45.1
  have h47 : CO K a u := h45.2.1
  have h48 : NC K a t := h45.2.2
  have h49 : CO K a A := («lemma:collinearorder» K A a h39).2.2.2.1
  have h50 : NC K a B := «lemma:NChelper» K A B K a h32 h38 h39 h40
  have h51 : SS t B K a := ⟨b, u, A, h47, h49, h46, h30, h48, h50⟩
  have h52 : (BE A X B) ∨ (X = B) ∨ (BE A B X) := Or.inl h13
  have h53 : RA A B X := «lemma:ray4» A X B (Or.inl h13) h8
  have h54 : SS t X K a := «lemma:sameside2» t B K a A X h51 h39 h53
  have h55 : NC K A t := «lemma:rightangleNC» K A t h43
  have h56 : NE A t := («lemma:NCdistinct» K A t h55).2.1
  have h57 : NE t A := «lemma:inequalitysymmetric» A t h56
  obtain ⟨s, h58⟩ := «lemma:extension» t A t A h57 h57
  have h59 : BE t A s := h58.1
  have h60 : BE s A t := «axiom:betweennesssymmetry» t A s h59
  have h61 : OS t K a s := ⟨A, h59, h49, h48⟩
  have h62 : SS X t K a := («lemma:samesidesymmetric» t X K a h54).1
  have h63 : OS X K a s := «lemma:planeseparation» X t K a s h62 h61
  have h64 : OS s K a X := «lemma:oppositesidesymmetric» X K a s h63
  obtain ⟨z, h65⟩ := id h64
  have h66 : BE s z X := h65.1
  have h67 : CO K a z := h65.2.1
  have h68 : NC K a s := h65.2.2
  have h69 : CO K a K := Or.inr (Or.inl h37)
  have h70 : CO A z K := «lemma:collinear5» K a A z K h40 h49 h67 h69
  have h71 : CO A K z := («lemma:collinearorder» A z K h70).2.2.2.1
  have h72 : NC A K s := «lemma:NChelper» K a s A K h68 h49 h69 h5
  have h73 : OS s A K X := ⟨z, h66, h71, h72⟩
  obtain ⟨k, h74⟩ := «lemma:extension» X K X K h23 h23
  have h75 : BE X K k := h74.1
  have h76 : BE k K X := «axiom:betweennesssymmetry» X K k h75
  have h77 : RR t A K := «lemma:8.2» K A t h43
  obtain ⟨f, g, h, h78⟩ := «lemma:acuteplusright» A K X t A K h26 h77
  have h79 : AS t A K A K X f g h := («lemma:anglesumcommutative» A K X t A K f g h h78).2
  obtain ⟨M, h80⟩ := «lemma:EuclidOriginal» s A t k K X f g h h60 h76 h73 h79
  have h81 : BE s A M := h80.1
  have h82 : BE k K M := h80.2
  have h83 : RA A t M := ⟨s, h81, h60⟩
  have h84 : RR K A M := «lemma:8.3» K A t M h43 h83
  have h85 : RA K X M := ⟨k, h82, h76⟩
  have h86 : (LT A X A K) ∧ (LT X K A K) := «lemma:legsmallerhypotenuse» A X K h24
  have h87 : LT X K A K := h86.2
  have h88 : (LT K A K M) ∧ (LT A M K M) := «lemma:legsmallerhypotenuse» K A M h84
  have h89 : LT K A K M := h88.1
  have h90 : EE A K K A := «cn:equalityreverse» A K
  have h91 : LT X K K A := «lemma:lessthancongruence» X K A K K A h87 h90
  have h92 : LT X K K M := «lemma:lessthantransitive» X K K A K M h91 h89
  have h93 : EE X K K X := «cn:equalityreverse» X K
  have h94 : LT K X K M := «lemma:lessthancongruence2» X K K M K X h92 h93
  have h95 : BE K X M := «lemma:lessthanbetween» K X M h94 h85
  have h96 : NC K A X := («lemma:NCorder» A X K h22).2.2.1
  have h97 : TR K A X := h96
  have h98 : B = B := «cn:equalityreflexive» B
  have h99 : CO A B B := Or.inr (Or.inr (Or.inl h98))
  have h100 : NE X B := («lemma:betweennotequal» A X B h13).1
  have h101 : NC X B K := «lemma:NChelper» A B K X B h16 h20 h99 h100
  have h102 : NC K B X := («lemma:NCorder» X B K h101).2.2.2.2
  have h103 : TR K B X := h102
  have h104 : EE K X K X := «cn:congruencereflexive» K X
  have h105 : EA A K X B K X := («proposition:08» K A X K B X h97 h103 h10 h104 h15).1
  have h106 : EA B K X A K X := «lemma:equalanglessymmetric» A K X B K X h105
  have h107 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := Or.inr (Or.inl h17)
  have h108 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h17)) h6
  have h109 : (BE K B B) ∨ (B = B) ∨ (BE K B B) := Or.inr (Or.inl h98)
  have h110 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl h98)) h7
  have h111 : EA B K X A K M := «lemma:equalangleshelper» B K X A K X A M h106 h108 h85
  have h112 : EA A K M B K X := «lemma:equalanglessymmetric» B K X A K M h111
  have h113 : EA A K M B K M := «lemma:equalangleshelper» A K M B K X B M h112 h110 h85
  have h114 : EE K M K M := «cn:congruencereflexive» K M
  have h115 : EE A M B M := («proposition:04» K A K B M M h10 h114 h113).1
  have h116 : EA K A M K B M := («proposition:04» K A K B M M h10 h114 h113).2.1
  have h117 : EA K M A K M B := («proposition:04» K A K B M M h10 h114 h113).2.2
  have h118 : EA K B M K A M := «lemma:equalanglessymmetric» K A M K B M h116
  have h119 : RR K B M := «lemma:equaltorightisright» K A M K B M h84 h118
  have h120 : NC K A M := «lemma:rightangleNC» K A M h84
  have h121 : NC A M K := («lemma:NCorder» K A M h120).2.1
  have h122 : EA A M K K M A := «lemma:ABCequalsCBA» A M K h121
  have h123 : NC K B M := «lemma:rightangleNC» K B M h119
  have h124 : NC K M B := («lemma:NCorder» K B M h123).2.2.2.1
  have h125 : EA K M B B M K := «lemma:ABCequalsCBA» K M B h124
  have h126 : EA A M K K M B := «lemma:equalanglestransitive» A M K K M A K M B h122 h117
  have h127 : EA A M K B M K := «lemma:equalanglestransitive» A M K K M B B M K h126 h125
  have h128 : (RR K A M) ∧ (RR K B M) ∧ (BE A X B) ∧ (BE K X M) ∧ (EA A M K B M K) ∧ (RR A X K) := ⟨h84, h119, h13, h95, h127, h24⟩
  exact ⟨M, X, h128⟩

end Euclid
