import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_EuclidOriginal
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_supplements
import EuclidLean.Prop10
import EuclidLean.Prop11
import EuclidLean.Prop23C
import EuclidLean.Prop32
import EuclidLean.PropIV_5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.33» (A B K L N : 𝕄) (h1 : NE A B) (h2 : NC K L N) :
    ∃ J X Y, (CI J X X A) ∧ (ON B J) ∧ (ON Y J) ∧ (EA A Y B K L N) := by
  have h3 : NC L K N := («lemma:NCorder» K L N h2).1
  have h4 : NE K L := («lemma:NCdistinct» K L N h2).1
  obtain ⟨l, h5⟩ := «lemma:extension» K L K L h4 h4
  have h6 : BE K L l := h5.1
  have h7 : NC N K L := («lemma:NCorder» K L N h2).2.2.1
  have h8 : TR N K L := h7
  have h9 : AS L N K N K L N L l := «proposition:32» N K L l h8 h6
  have h10 : AS N K L L N K N L l := («lemma:anglesumcommutative» L N K N K L N L l h9).2
  obtain ⟨F, h11⟩ := «proposition:10» A B h1
  have h12 : BE A F B := h11.1
  obtain ⟨h, h13⟩ := «proposition:11» A F B h12
  have h14 : NC A F h := «lemma:rightangleNC» A F h h13
  have h15 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
  have h16 : A = A := «cn:equalityreflexive» A
  have h17 : CO A F A := Or.inr (Or.inl h16)
  have h18 : NE A F := («lemma:betweennotequal» A F B h12).2.1
  have h19 : NC A B h := «lemma:NChelper» A F h A B h14 h17 h15 h1
  have h20 : NC K L N := h2
  have h21 : NC N K L := h7
  obtain ⟨a, y, h22⟩ := «proposition:23C» A B N K L h h1 h21 h19
  have h23 : RA A B y := h22.1
  have h24 : EA a A y N K L := h22.2.1
  have h25 : SS a h A B := h22.2.2
  have h26 : NE B A := «lemma:inequalitysymmetric» A B h1
  have h27 : NC B A h := («lemma:NCorder» A B h h19).1
  have h28 : NC K N L := («lemma:NCorder» N K L h21).1
  have h29 : NC L N K := («lemma:NCorder» K L N h20).2.1
  obtain ⟨b, z, h30⟩ := «proposition:23C» B A L N K h h26 h29 h27
  have h31 : RA B A z := h30.1
  have h32 : EA b B z L N K := h30.2.1
  have h33 : SS b h B A := h30.2.2
  have h34 : EA N K L a A y := «lemma:equalanglessymmetric» a A y N K L h24
  have h35 : NC a A y := «lemma:equalanglesNC» N K L a A y h34
  have h36 : NE A a := («lemma:NCdistinct» a A y h35).2.2.2.1
  have h37 : a = a := «cn:equalityreflexive» a
  have h38 : (BE A a a) ∨ (a = a) ∨ (BE A a a) := Or.inr (Or.inl h37)
  have h39 : RA A a a := «lemma:ray4» A a a (Or.inr (Or.inl h37)) h36
  have h40 : RA A y B := «lemma:ray5» A B y h23
  have h41 : EA N K L a A B := «lemma:equalangleshelper» N K L a A y a B h34 h39 h40
  have h42 : EA a A B N K L := «lemma:equalanglessymmetric» N K L a A B h41
  have h43 : EA L N K b B z := «lemma:equalanglessymmetric» b B z L N K h32
  have h44 : NC b B z := «lemma:equalanglesNC» L N K b B z h43
  have h45 : NE B b := («lemma:NCdistinct» b B z h44).2.2.2.1
  have h46 : b = b := «cn:equalityreflexive» b
  have h47 : (BE B b b) ∨ (b = b) ∨ (BE B b b) := Or.inr (Or.inl h46)
  have h48 : RA B b b := «lemma:ray4» B b b (Or.inr (Or.inl h46)) h45
  have h49 : RA B z A := «lemma:ray5» B A z h31
  have h50 : EA L N K b B A := «lemma:equalangleshelper» L N K b B z b A h43 h48 h49
  have h51 : SS b h A B := «lemma:samesideflip» b h B A h33
  have h52 : SS h b A B := («lemma:samesidesymmetric» b h A B h51).1
  have h53 : SS a b A B := «lemma:samesidetransitive» a h A B b h25 h52
  have h54 : SS b a A B := («lemma:samesidesymmetric» a b A B h53).1
  obtain ⟨u, r, s, h55⟩ := id h53
  have h56 : NC A B a := h55.2.2.2.2.1
  have h57 : NC A B b := h55.2.2.2.2.2
  have h58 : NE a A := «lemma:inequalitysymmetric» A a h36
  obtain ⟨p, h59⟩ := «lemma:extension» a A a A h58 h58
  have h60 : BE a A p := h59.1
  have h61 : CO A B A := Or.inr (Or.inl h16)
  have h62 : OS a A B p := ⟨A, h60, h61, h56⟩
  have h63 : OS b A B p := «lemma:planeseparation» b a A B p h54 h62
  have h64 : OS p A B b := «lemma:oppositesidesymmetric» b A B p h63
  have h65 : BE p A a := «axiom:betweennesssymmetry» a A p h60
  have h66 : NE b B := «lemma:inequalitysymmetric» B b h45
  obtain ⟨q, h67⟩ := «lemma:extension» b B b B h66 h66
  have h68 : BE b B q := h67.1
  have h69 : BE q B b := «axiom:betweennesssymmetry» b B q h68
  have h70 : NC b B A := («lemma:NCorder» A B b h57).2.2.2.2
  have h71 : EA A B b b B A := «lemma:ABCequalsCBA» A B b h57
  have h72 : EA b B A L N K := «lemma:equalanglessymmetric» L N K b B A h50
  have h73 : EA A B b L N K := «lemma:equalanglestransitive» A B b b B A L N K h71 h72
  have h74 : EA L N K A B b := «lemma:equalanglessymmetric» A B b L N K h73
  have h75 : EA N K L a A B := «lemma:equalanglessymmetric» a A B N K L h42
  have h76 : AS a A B A B b N L l := «lemma:anglesumrespectscongruence» N K L L N K N L l a A B A B b h10 h75 h74
  obtain ⟨Y, h77⟩ := «lemma:EuclidOriginal» p A a q B b N L l h65 h69 h64 h76
  have h78 : BE p A Y := h77.1
  have h79 : BE q B Y := h77.2
  obtain ⟨g, h80⟩ := id h64
  have h81 : NC A B p := h80.2.2
  have h82 : OS p A B Y := ⟨A, h78, h61, h81⟩
  have h83 : OS Y A B p := «lemma:oppositesidesymmetric» p A B Y h82
  obtain ⟨e, h84⟩ := id h83
  have h85 : NC A B Y := h84.2.2
  have h86 : RA A a Y := ⟨p, h78, h65⟩
  have h87 : RA B b Y := ⟨q, h79, h69⟩
  have h88 : NC a A B := («lemma:NCorder» A B a h56).2.2.1
  have h89 : EA a A B a A B := «lemma:equalanglesreflexive» a A B h88
  have h90 : B = B := «cn:equalityreflexive» B
  have h91 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h90)
  have h92 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h90)) h1
  have h93 : EA a A B Y A B := «lemma:equalangleshelper» a A B a A B Y B h89 h86 h92
  have h94 : EA A B b A B b := «lemma:equalanglesreflexive» A B b h57
  have h95 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h16)
  have h96 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h16)) h26
  have h97 : EA A B b A B Y := «lemma:equalangleshelper» A B b A B b A Y h94 h96 h87
  have h98 : NC Y A B := («lemma:NCorder» A B Y h85).2.2.1
  have h99 : NC A Y B := («lemma:NCorder» Y A B h98).1
  have h100 : NE A Y := («lemma:NCdistinct» A Y B h99).1
  obtain ⟨w, h101⟩ := «lemma:extension» A Y A Y h100 h100
  have h102 : BE A Y w := h101.1
  have h103 : NC B A Y := («lemma:NCorder» A B Y h85).1
  have h104 : TR B A Y := h103
  have h105 : AS Y B A B A Y B Y w := «proposition:32» B A Y w h104 h102
  have h106 : EA A B Y Y B A := «lemma:ABCequalsCBA» A B Y h85
  have h107 : EA L N K A B Y := «lemma:equalanglestransitive» L N K A B b A B Y h74 h97
  have h108 : EA L N K Y B A := «lemma:equalanglestransitive» L N K A B Y Y B A h107 h106
  have h109 : EA Y A B B A Y := «lemma:ABCequalsCBA» Y A B h98
  have h110 : EA N K L Y A B := «lemma:equalanglestransitive» N K L a A B Y A B h75 h93
  have h111 : EA N K L B A Y := «lemma:equalanglestransitive» N K L Y A B B A Y h110 h109
  have h112 : EA N L l B Y w := «lemma:angleaddition» L N K N K L N L l Y B A B A Y B Y w h9 h108 h111 h105
  have h113 : CO A Y w := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h102))))
  have h114 : CO Y A w := («lemma:collinearorder» A Y w h113).1
  have h115 : Y = Y := «cn:equalityreflexive» Y
  have h116 : CO Y A Y := Or.inr (Or.inl h115)
  have h117 : NE Y w := («lemma:betweennotequal» A Y w h102).1
  have h118 : NE w Y := «lemma:inequalitysymmetric» Y w h117
  have h119 : NC w Y B := «lemma:NChelper» Y A B w Y h98 h114 h116 h118
  have h120 : EA w Y B B Y w := «lemma:ABCequalsCBA» w Y B h119
  have h121 : EA B Y w N L l := «lemma:equalanglessymmetric» N L l B Y w h112
  have h122 : CO K L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h123 : CO L K l := («lemma:collinearorder» K L l h122).1
  have h124 : L = L := «cn:equalityreflexive» L
  have h125 : CO L K L := Or.inr (Or.inl h124)
  have h126 : NE L l := («lemma:betweennotequal» K L l h6).1
  have h127 : NE l L := «lemma:inequalitysymmetric» L l h126
  have h128 : NC l L N := «lemma:NChelper» L K N l L h3 h123 h125 h127
  have h129 : NC N L l := («lemma:NCorder» l L N h128).2.2.2.2
  have h130 : EA N L l l L N := «lemma:ABCequalsCBA» N L l h129
  have h131 : EA w Y B N L l := «lemma:equalanglestransitive» w Y B B Y w N L l h120 h121
  have h132 : EA w Y B l L N := «lemma:equalanglestransitive» w Y B N L l l L N h131 h130
  have h133 : NE Y B := («lemma:NCdistinct» w Y B h119).2.1
  have h134 : (BE Y B B) ∨ (B = B) ∨ (BE Y B B) := Or.inr (Or.inl h90)
  have h135 : RA Y B B := «lemma:ray4» Y B B (Or.inr (Or.inl h90)) h133
  have h136 : BE w Y A := «axiom:betweennesssymmetry» A Y w h102
  have h137 : SU w Y B B A := ⟨h135, h136⟩
  have h138 : NE L N := («lemma:NCdistinct» L N K h29).1
  have h139 : N = N := «cn:equalityreflexive» N
  have h140 : (BE L N N) ∨ (N = N) ∨ (BE L N N) := Or.inr (Or.inl h139)
  have h141 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl h139)) h138
  have h142 : BE l L K := «axiom:betweennesssymmetry» K L l h6
  have h143 : SU l L N N K := ⟨h141, h142⟩
  have h144 : EA B Y A N L K := «lemma:supplements» w Y B l L N B A N K h132 h137 h143
  have h145 : EA A Y B B Y A := «lemma:ABCequalsCBA» A Y B h99
  have h146 : EA A Y B N L K := «lemma:equalanglestransitive» A Y B B Y A N L K h145 h144
  have h147 : NC N L K := («lemma:NCorder» L N K h29).1
  have h148 : EA N L K K L N := «lemma:ABCequalsCBA» N L K h147
  have h149 : EA A Y B K L N := «lemma:equalanglestransitive» A Y B N L K K L N h146 h148
  obtain ⟨X, J, h150⟩ := «proposition:IV.5» A Y B h99
  have h151 : ON Y J := h150.2.1
  have h152 : ON B J := h150.2.2.1
  have h153 : CI J X X A := h150.1
  have h154 : (CI J X X A) ∧ (ON B J) ∧ (ON Y J) ∧ (EA A Y B K L N) := ⟨h153, h152, h151, h149⟩
  exact ⟨J, X, Y, h154⟩

end Euclid
