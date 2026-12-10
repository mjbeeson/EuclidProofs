import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_crossbar
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.Prop16

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:17» (A B C : 𝕄) (h1 : TR A B C) :
    ∃ X Y Z, AS A B C B C A X Y Z := by
  have h2 : NC A B C := h1
  have h3 : NE B C := («lemma:NCdistinct» A B C h2).2.1
  obtain ⟨D, h4⟩ := «lemma:extension» B C B C h3 h3
  have h5 : BE B C D := h4.1
  have h6 : NC B C A := («lemma:NCorder» A B C h2).2.1
  have h7 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h8 : B = B := «cn:equalityreflexive» B
  have h9 : CO B C B := Or.inr (Or.inl h8)
  have h10 : NE B D := («lemma:betweennotequal» B C D h5).2.2
  have h11 : NC B D A := «lemma:NChelper» B C A B D h6 h9 h7 h10
  have h12 : NC A D B := («lemma:NCorder» B D A h11).2.2.2.2
  have h13 : AO C B A A C D := («proposition:16» A B C D h1 h5).2
  have h14 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h2
  have h15 : AO A B C A C D := «lemma:angleorderrespectscongruence2» C B A A C D A B C h13 h14
  obtain ⟨a, e, d, h16⟩ := id h15
  have h17 : BE a e d := h16.1
  have h18 : RA C A a := h16.2.1
  have h19 : RA C D d := h16.2.2.1
  have h20 : EA A B C A C e := h16.2.2.2
  have h21 : RA C a A := «lemma:ray5» C A a h18
  have h22 : RA C d D := «lemma:ray5» C D d h19
  have h23 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h24 : C = C := «cn:equalityreflexive» C
  have h25 : CO B C C := Or.inr (Or.inr (Or.inl h24))
  have h26 : NC B C A := («lemma:NCorder» A B C h2).2.1
  have h27 : NE C D := («lemma:betweennotequal» B C D h5).1
  have h28 : NC C D A := «lemma:NChelper» B C A C D h26 h25 h23 h27
  have h29 : CO C D C := Or.inr (Or.inl h24)
  have h30 : CO C D d := «lemma:rayimpliescollinear» C D d h19
  have h31 : NE C d := «lemma:ray2» C d D h22
  have h32 : NC C d A := «lemma:NChelper» C D A C d h28 h29 h30 h31
  have h33 : NC C A d := («lemma:NCorder» C d A h32).2.2.2.1
  have h34 : CO C A a := «lemma:rayimpliescollinear» C A a h18
  have h35 : CO C A C := Or.inr (Or.inl h24)
  have h36 : NE C a := «lemma:ray2» C a A h21
  have h37 : NC C a d := «lemma:NChelper» C A d C a h33 h35 h34 h36
  have h38 : NC a C d := («lemma:NCorder» C a d h37).1
  have h39 : NC D A C := («lemma:NCorder» C D A h28).2.1
  have h40 : TR a C d := h38
  obtain ⟨E, h41⟩ := «lemma:crossbar» a C d e A D h40 h17 h21 h22
  have h42 : RA C e E := h41.1
  have h43 : RA C E e := «lemma:ray5» C e E h42
  have h44 : BE A E D := h41.2
  have h45 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h44))))
  have h46 : CO D A E := («lemma:collinearorder» A E D h45).2.2.1
  have h47 : A = A := «cn:equalityreflexive» A
  have h48 : CO D A A := Or.inr (Or.inr (Or.inl h47))
  have h49 : NE A E := («lemma:betweennotequal» A E D h44).2.1
  have h50 : NE E A := «lemma:inequalitysymmetric» A E h49
  have h51 : NC E A C := «lemma:NChelper» D A C E A h39 h46 h48 h50
  have h52 : NC A C E := («lemma:NCorder» E A C h51).2.1
  have h53 : NC C E A := («lemma:NCorder» A C E h52).2.1
  have h54 : CO C E e := «lemma:rayimpliescollinear» C E e h43
  have h55 : C = C := «cn:equalityreflexive» C
  have h56 : CO C E C := Or.inr (Or.inl h55)
  have h57 : NE C e := «lemma:ray2» C e E h42
  have h58 : NC C e A := «lemma:NChelper» C E A C e h53 h56 h54 h57
  have h59 : NC A C e := («lemma:NCorder» C e A h58).2.2.1
  have h60 : CO C A a := «lemma:rayimpliescollinear» C A a h18
  have h61 : CO A C a := («lemma:collinearorder» C A a h60).1
  have h62 : CO A C C := Or.inr (Or.inr (Or.inl h55))
  have h63 : NE C a := «lemma:ray2» C a A h21
  have h64 : NE a C := «lemma:inequalitysymmetric» C a h63
  have h65 : NC a C e := «lemma:NChelper» A C e a C h59 h61 h62 h64
  have h66 : NC E C A := («lemma:NCorder» C E A h53).1
  have h67 : EA a C e a C e := «lemma:equalanglesreflexive» a C e h65
  have h68 : EA a C e A C E := «lemma:equalangleshelper» a C e a C e A E h67 h21 h42
  have h69 : e = e := «cn:equalityreflexive» e
  have h70 : NE C e := «lemma:ray2» C e E h42
  have h71 : RA C e e := «lemma:ray4» C e e (Or.inr (Or.inl h69)) h70
  have h72 : EA A C e A C e := «lemma:equalanglesreflexive» A C e h59
  have h73 : EA A C e a C e := «lemma:equalangleshelper» A C e A C e a e h72 h18 h71
  have h74 : EA A B C a C e := «lemma:equalanglestransitive» A B C A C e a C e h20 h73
  have h75 : EA A B C A C E := «lemma:equalanglestransitive» A B C a C e A C E h74 h68
  have h76 : B = B := «cn:equalityreflexive» B
  obtain ⟨F, h77⟩ := «postulate:Pasch-inner» A E D B C h44 h5 h12
  have h78 : BE A F C := h77.1
  have h79 : BE B F E := h77.2
  have h80 : NC A C B := («lemma:NCorder» A B C h2).2.2.2.1
  have h81 : CO A F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h78))))
  have h82 : CO A C F := («lemma:collinearorder» A F C h81).2.2.2.1
  have h83 : CO A C C := Or.inr (Or.inr (Or.inl h55))
  have h84 : NE F C := («lemma:betweennotequal» A F C h78).1
  have h85 : NC F C B := «lemma:NChelper» A C B F C h80 h82 h83 h84
  have h86 : NC B C F := («lemma:NCorder» F C B h85).2.2.2.2
  have h87 : BE E F B := «axiom:betweennesssymmetry» B F E h79
  have h88 : EA A C E E C A := «lemma:ABCequalsCBA» A C E h52
  have h89 : EA A B C E C A := «lemma:equalanglestransitive» A B C A C E E C A h75 h88
  have h90 : EA E C A E C A := «lemma:equalanglesreflexive» E C A h66
  have h91 : BE C F A := «axiom:betweennesssymmetry» A F C h78
  have h92 : NE C F := («lemma:betweennotequal» C F A h91).2.1
  have h93 : RA C F A := «lemma:ray4» C A F (Or.inr (Or.inr (h91))) h92
  have h94 : RA C A F := «lemma:ray5» C F A h93
  have h95 : E = E := «cn:equalityreflexive» E
  have h96 : NE C E := («lemma:NCdistinct» C E A h53).1
  have h97 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl h95)) h96
  have h98 : EA E C A E C F := «lemma:equalangleshelper» E C A E C A E F h90 h97 h94
  have h99 : EA A B C E C F := «lemma:equalanglestransitive» A B C E C A E C F h89 h98
  have h100 : NC B C A := («lemma:NCorder» A B C h2).2.1
  have h101 : EA B C A B C A := «lemma:equalanglesreflexive» B C A h100
  have h102 : NE C B := («lemma:NCdistinct» F C B h85).2.1
  have h103 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h76)) h102
  have h104 : EA B C A B C F := «lemma:equalangleshelper» B C A B C A B F h101 h103 h94
  have h105 : EA B C F F C B := «lemma:ABCequalsCBA» B C F h86
  have h106 : EA B C A F C B := «lemma:equalanglestransitive» B C A B C F F C B h104 h105
  have h107 : AS A B C B C A E C B := ⟨F, h99, h106, h87⟩
  exact ⟨E, C, B, h107⟩

end Euclid
