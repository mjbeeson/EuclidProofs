import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_interior5
import EuclidLean.L_layoff
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray5
import EuclidLean.L_sameside2
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.Prop04
import EuclidLean.Prop23C
import EuclidLean.Prop42

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:42B» (a b c e J D K B E C R : 𝕄) (h1 : TR a b c) (h2 : MI b e c) (h3 : NC J D K) (h4 : MI B E C) (h5 : EE E C e c) (h6 : NC R E C) :
    ∃ X Z, (PG X E C Z) ∧ (EF a b e c X E C Z) ∧ (EA C E X J D K) ∧ (SS R X E C) := by
  have h7 : (BE B E C) ∧ (EE B E E C) := h4
  have h8 : BE B E C := h7.1
  have h9 : (BE b e c) ∧ (EE b e e c) := h2
  have h10 : BE b e c := h9.1
  have h11 : EE b e e c := h9.2
  have h12 : NE B C := («lemma:betweennotequal» B E C h8).2.2
  have h13 : NC a b c := h1
  have h14 : NC E C R := («lemma:NCorder» R E C h6).2.1
  have h15 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h16 : CO E C B := («lemma:collinearorder» B E C h15).2.1
  have h17 : C = C := «cn:equalityreflexive» C
  have h18 : CO E C C := Or.inr (Or.inr (Or.inl h17))
  have h19 : NC B C R := «lemma:NChelper» E C R B C h14 h16 h18 h12
  obtain ⟨P, H, h20⟩ := «proposition:23C» B C a b c R h12 h13 h19
  have h21 : RA B C H := h20.1
  have h22 : EA P B H a b c := h20.2.1
  have h23 : SS P R B C := h20.2.2
  have h24 : EE E C e c := h5
  have h25 : EE B E E C := h7.2
  have h26 : EE B E e c := «lemma:congruencetransitive» B E E C e c h25 h24
  have h27 : EE E C B E := «lemma:congruencesymmetric» B E E C h25
  have h28 : EE E C e c := «lemma:congruencetransitive» E C B E e c h27 h26
  have h29 : EE B E e c := «lemma:congruencetransitive» B E E C e c h25 h28
  have h30 : EE e c b e := «lemma:congruencesymmetric» b e e c h11
  have h31 : EE B E b e := «lemma:congruencetransitive» B E e c b e h29 h30
  have h32 : EE B C b c := «cn:sumofparts» B E b e C c h31 h28 h8 h10
  have h33 : EA a b c P B H := «lemma:equalanglessymmetric» P B H a b c h22
  have h34 : RA B H C := «lemma:ray5» B C H h21
  obtain ⟨v1_X, v2_U, v3_V, h35'⟩ := id h23
  have h35 : NC B C P := h35'.2.2.2.2.1
  have h36 : NE B P := («lemma:NCdistinct» B C P h35).2.2.1
  have h37 : NC a b c := h1
  have h38 : NE b a := («lemma:NCdistinct» a b c h37).2.2.2.1
  obtain ⟨A, h39⟩ := «lemma:layoff» B P b a h36 h38
  have h40 : RA B P A := h39.1
  have h41 : EE B A b a := h39.2
  have h42 : EA a b c A B C := «lemma:equalangleshelper» a b c P B H A C h33 h40 h34
  have h43 : EA A B C a b c := «lemma:equalanglessymmetric» a b c A B C h42
  have h44 : NC A B C := «lemma:equalanglesNC» a b c A B C h42
  have h45 : TR A B C := h44
  have h46 : EE A C a c := («proposition:04» B A b a C c h41 h32 h43).1
  have h47 : EE A B a b := («lemma:congruenceflip» B A b a h41).1
  have h48 : EE B A b a := h39.2
  have h49 : EE C A c a := («lemma:congruenceflip» A C a c h46).1
  have h50 : EE B E b e := h31
  have h51 : EE E A e a := «lemma:interior5» B E C b e c A a h8 h10 h50 h28 h48 h49
  have h52 : EE A E a e := («lemma:congruenceflip» E A e a h51).1
  have h53 : EE A B a b := h47
  have h54 : EE E B e b := («lemma:congruenceflip» B E b e h50).1
  have h55 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h56 : CO B C E := («lemma:collinearorder» B E C h55).2.2.2.1
  have h57 : NC B C A := («lemma:NCorder» A B C h44).2.1
  have h58 : B = B := «cn:equalityreflexive» B
  have h59 : CO B C B := Or.inr (Or.inl h58)
  have h60 : NE B E := («lemma:betweennotequal» B E C h8).2.1
  have h61 : NC B E A := «lemma:NChelper» B C A B E h57 h59 h56 h60
  have h62 : NC A E B := («lemma:NCorder» B E A h61).2.2.2.2
  have h63 : CO b e c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h64 : CO b c e := («lemma:collinearorder» b e c h63).2.2.2.1
  have h65 : NC b c a := («lemma:NCorder» a b c h37).2.1
  have h66 : b = b := «cn:equalityreflexive» b
  have h67 : CO b c b := Or.inr (Or.inl h66)
  have h68 : NE b e := («lemma:betweennotequal» b e c h10).2.1
  have h69 : NC b e a := «lemma:NChelper» b c a b e h65 h67 h64 h68
  have h70 : NC a e b := («lemma:NCorder» b e a h69).2.2.2.2
  have h71 : TR A E B := h62
  have h72 : TC A E B a e b := ⟨h52, h54, h53, h71⟩
  have h73 : ET A E B a e b := «axiom:congruentequal» A E B a e b h72
  have h74 : EE A C a c := h46
  have h75 : EE E C e c := h5
  have h76 : CO C B E := («lemma:collinearorder» B C E h56).1
  have h77 : NE E C := («lemma:betweennotequal» B E C h8).1
  have h78 : NE C E := «lemma:inequalitysymmetric» E C h77
  have h79 : NC C B A := («lemma:NCorder» B C A h57).1
  have h80 : C = C := «cn:equalityreflexive» C
  have h81 : CO C B C := Or.inr (Or.inl h80)
  have h82 : NC C E A := «lemma:NChelper» C B A C E h79 h81 h76 h78
  have h83 : NC A E C := («lemma:NCorder» C E A h82).2.2.2.2
  have h84 : TR A E C := h83
  have h85 : TC A E C a e c := ⟨h52, h75, h74, h84⟩
  have h86 : ET A E C a e c := «axiom:congruentequal» A E C a e c h85
  have h87 : E = E := «cn:equalityreflexive» E
  have h88 : CO A E E := Or.inr (Or.inr (Or.inl h87))
  have h89 : OS B A E C := ⟨E, h8, h88, h62⟩
  have h90 : e = e := «cn:equalityreflexive» e
  have h91 : CO a e e := Or.inr (Or.inr (Or.inl h90))
  have h92 : OS b a e c := ⟨e, h10, h91, h70⟩
  have h93 : EF A B E C a b e c := «axiom:paste3» A E B a e b C c E e h73 h86 h8 (Or.inr (Or.inr (h87))) h10 (Or.inr (Or.inr (h90)))
  have h94 : EF a b e c A B E C := «axiom:EFsymmetric» A B E C a b e c h93
  obtain ⟨F, G, h95⟩ := «proposition:42» A B C J D K E h45 h3 h4
  have h96 : PG F E C G := h95.1
  have h97 : EF A B E C F E C G := h95.2.1
  have h98 : EF a b e c F E C G := «axiom:EFtransitive» a b e c A B E C F E C G h94 h97
  have h99 : EA C E F J D K := h95.2.2.1
  have h100 : SS P R B C := h20.2.2
  have h101 : RA B P A := h39.1
  have h102 : CO C B E := h76
  have h103 : NE C E := h78
  have h104 : SS R P B C := («lemma:samesidesymmetric» P R B C h100).1
  have h105 : CO B B C := Or.inl h58
  have h106 : SS R A B C := «lemma:sameside2» R P B C B A h104 h105 h101
  have h107 : SS R A C B := «lemma:samesideflip» R A B C h106
  have h108 : SS R A C E := «lemma:samesidecollinear» R A C B E h107 h102 h103
  have h109 : SS A R C E := («lemma:samesidesymmetric» R A C E h108).1
  have h110 : SS A R E C := «lemma:samesideflip» A R C E h109
  have h111 : CO F G A := h95.2.2.2
  have h112 : CO G F A := («lemma:collinearorder» F G A h111).1
  have h113 : PR F G E C := h96.2
  have h114 : PR E C F G := «lemma:parallelsymmetric» F G E C h113
  have h115 : PR E C G F := («lemma:parallelflip» E C F G h114).2.1
  have h129 : SS R F E C := by
    have hor : (A = F) ∨ (NE A F) := Classical.byCases (fun h : A = F => Or.inl h) (fun h => Or.inr h)
    rcases hor with h117 | h121
    · have h118 : SS R A E C := «lemma:samesideflip» R A C E h108
      have h119 : SS R F E C := by subst h117; exact h118
      exact h119
    · have h122 : PR E C A F := «lemma:collinearparallel» E C G F A h115 h112 h121
      have h123 : PR E C F A := («lemma:parallelflip» E C A F h122).2.1
      have h124 : TP E C F A := «lemma:paralleldef2B» E C F A h123
      have h125 : SS F A E C := h124.2.2.2
      have h126 : SS F R E C := «lemma:samesidetransitive» F A E C R h125 h110
      have h127 : SS R F E C := («lemma:samesidesymmetric» F R E C h126).1
      exact h127
  have h130 : (PG F E C G) ∧ (EF a b e c F E C G) ∧ (EA C E F J D K) ∧ (SS R F E C) := ⟨h96, h98, h99, h129⟩
  exact ⟨F, G, h130⟩

end Euclid
