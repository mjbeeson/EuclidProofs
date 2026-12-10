import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angleordertransitive
import EuclidLean.L_anglesofrightareacute
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossbar
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_footbetween
import EuclidLean.L_footonray
import EuclidLean.L_halfangleisacute
import EuclidLean.L_hypotenuseleg
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_ray1
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_rightangleNC
import EuclidLean.L_supplementinequality
import EuclidLean.L_supplements2
import EuclidLean.L_trichotomy2
import EuclidLean.Prop08
import EuclidLean.Prop09
import EuclidLean.Prop12
import EuclidLean.Prop13
import EuclidLean.Prop26B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.4» (A B C : 𝕄) (h1 : NC A B C) :
    ∃ J D E F G, (CI J D D E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C A J G) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G A) := by
  have h2 : NE A B := («lemma:NCdistinct» A B C h1).1
  have h3 : NE B C := («lemma:NCdistinct» A B C h1).2.1
  have h4 : NE A C := («lemma:NCdistinct» A B C h1).2.2.1
  have h5 : NE B A := «lemma:inequalitysymmetric» A B h2
  have h6 : NE C B := «lemma:inequalitysymmetric» B C h3
  have h7 : NE C A := «lemma:inequalitysymmetric» A C h4
  obtain ⟨p, h8⟩ := «proposition:09» A B C h1
  have h9 : EA A B p p B C := h8.1
  have h10 : IA A B C p := h8.2
  obtain ⟨x, y, h11⟩ := id h10
  have h12 : RA B A x := h11.1
  have h13 : RA B C y := h11.2.1
  have h14 : BE x p y := h11.2.2
  have h15 : CO B A x := «lemma:rayimpliescollinear» B A x h12
  have h16 : NE B x := «lemma:raystrict» B A x h12
  have h17 : B = B := «cn:equalityreflexive» B
  have h18 : CO B A B := Or.inr (Or.inl h17)
  have h19 : NC B A C := («lemma:NCorder» A B C h1).1
  have h20 : NC B x C := «lemma:NChelper» B A C B x h19 h18 h15 h16
  have h21 : NC B C x := («lemma:NCorder» B x C h20).2.2.2.1
  have h22 : CO B C y := «lemma:rayimpliescollinear» B C y h13
  have h23 : NE B y := «lemma:raystrict» B C y h13
  have h24 : CO B C B := Or.inr (Or.inl h17)
  have h25 : NC B y x := «lemma:NChelper» B C x B y h21 h24 h22 h23
  have h26 : NC x B y := («lemma:NCorder» B y x h25).2.2.1
  have h27 : TR x B y := h26
  have h28 : RA B x A := «lemma:ray5» B A x h12
  have h29 : RA B y C := «lemma:ray5» B C y h13
  obtain ⟨b, h30⟩ := «lemma:crossbar» x B y p A C h27 h14 h28 h29
  have h31 : RA B p b := h30.1
  have h32 : BE A b C := h30.2
  have h33 : EA p B C A B p := «lemma:equalanglessymmetric» A B p p B C h9
  have h34 : NC A B p := «lemma:equalanglesNC» p B C A B p h33
  have h35 : NE B p := («lemma:NCdistinct» A B p h34).2.1
  have h36 : EA A B p A B p := «lemma:equalanglesreflexive» A B p h34
  have h37 : A = A := «cn:equalityreflexive» A
  have h38 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h37)
  have h39 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h37)) h5
  have h40 : EA A B p A B b := «lemma:equalangleshelper» A B p A B p A b h36 h39 h31
  have h41 : EA A B b A B p := «lemma:equalanglessymmetric» A B p A B b h40
  have h42 : EA A B b p B C := «lemma:equalanglestransitive» A B b A B p p B C h41 h9
  have h43 : NC p B C := «lemma:equalanglesNC» A B b p B C h42
  have h44 : EA p B C p B C := «lemma:equalanglesreflexive» p B C h43
  have h45 : C = C := «cn:equalityreflexive» C
  have h46 : (BE B C C) ∨ (C = C) ∨ (BE B C C) := Or.inr (Or.inl h45)
  have h47 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h45)) h3
  have h48 : EA p B C b B C := «lemma:equalangleshelper» p B C p B C b C h44 h31 h47
  have h49 : EA A B b b B C := «lemma:equalanglestransitive» A B b p B C b B C h42 h48
  have h50 : NC B C A := («lemma:NCorder» A B C h1).2.1
  obtain ⟨q, h51⟩ := «proposition:09» B C A h50
  have h52 : EA B C q q C A := h51.1
  have h53 : IA B C A q := h51.2
  obtain ⟨s, t, h54⟩ := id h53
  have h55 : RA C B s := h54.1
  have h56 : RA C A t := h54.2.1
  have h57 : BE s q t := h54.2.2
  have h58 : CO C B s := «lemma:rayimpliescollinear» C B s h55
  have h59 : NE C s := «lemma:raystrict» C B s h55
  have h60 : CO C B C := Or.inr (Or.inl h45)
  have h61 : NC C B A := («lemma:NCorder» B C A h50).1
  have h62 : NC C s A := «lemma:NChelper» C B A C s h61 h60 h58 h59
  have h63 : NC C A s := («lemma:NCorder» C s A h62).2.2.2.1
  have h64 : CO C A t := «lemma:rayimpliescollinear» C A t h56
  have h65 : NE C t := «lemma:raystrict» C A t h56
  have h66 : CO C A C := Or.inr (Or.inl h45)
  have h67 : NC C t s := «lemma:NChelper» C A s C t h63 h66 h64 h65
  have h68 : NC s C t := («lemma:NCorder» C t s h67).2.2.1
  have h69 : TR s C t := h68
  have h70 : RA C s B := «lemma:ray5» C B s h55
  have h71 : BE C b A := «axiom:betweennesssymmetry» A b C h32
  have h72 : (BE C b A) ∨ (b = A) ∨ (BE C A b) := Or.inl h71
  have h73 : RA C A b := «lemma:ray4» C b A (Or.inl h71) h7
  have h74 : RA C t b := «lemma:ray3» C A t b h56 h73
  obtain ⟨D, h75⟩ := «lemma:crossbar» s C t q B b h69 h57 h70 h74
  have h76 : RA C q D := h75.1
  have h77 : BE B D b := h75.2
  have h78 : NE B b := («lemma:betweennotequal» B D b h77).2.2
  have h79 : (BE B D b) ∨ (D = b) ∨ (BE B b D) := Or.inl h77
  have h80 : RA B b D := «lemma:ray4» B D b (Or.inl h77) h78
  have h81 : NC A B b := «lemma:equalanglesNC» A B p A B b h40
  have h82 : EA A B b A B b := «lemma:equalanglesreflexive» A B b h81
  have h83 : EA A B b A B D := «lemma:equalangleshelper» A B b A B b A D h82 h39 h80
  have h84 : EA A B D A B b := «lemma:equalanglessymmetric» A B b A B D h83
  have h85 : EA A B D b B C := «lemma:equalanglestransitive» A B D A B b b B C h84 h49
  have h86 : NC b B C := «lemma:equalanglesNC» A B D b B C h85
  have h87 : EA b B C b B C := «lemma:equalanglesreflexive» b B C h86
  have h88 : EA b B C D B C := «lemma:equalangleshelper» b B C b B C D C h87 h80 h47
  have h89 : EA A B D D B C := «lemma:equalanglestransitive» A B D b B C D B C h85 h88
  have h90 : EA q C A B C q := «lemma:equalanglessymmetric» B C q q C A h52
  have h91 : NC B C q := «lemma:equalanglesNC» q C A B C q h90
  have h92 : NE C q := («lemma:NCdistinct» B C q h91).2.1
  have h93 : EA B C q B C q := «lemma:equalanglesreflexive» B C q h91
  have h94 : (BE C B B) ∨ (B = B) ∨ (BE C B B) := Or.inr (Or.inl h17)
  have h95 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h17)) h6
  have h96 : EA B C q B C D := «lemma:equalangleshelper» B C q B C q B D h93 h95 h76
  have h97 : EA B C D B C q := «lemma:equalanglessymmetric» B C q B C D h96
  have h98 : EA B C D q C A := «lemma:equalanglestransitive» B C D B C q q C A h97 h52
  have h99 : NC q C A := «lemma:equalanglesNC» B C D q C A h98
  have h100 : EA q C A q C A := «lemma:equalanglesreflexive» q C A h99
  have h101 : (BE C A A) ∨ (A = A) ∨ (BE C A A) := Or.inr (Or.inl h37)
  have h102 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h37)) h7
  have h103 : EA q C A D C A := «lemma:equalangleshelper» q C A q C A D A h100 h76 h102
  have h104 : EA B C D D C A := «lemma:equalanglestransitive» B C D q C A D C A h98 h103
  have h105 : EA D B C A B D := «lemma:equalanglessymmetric» A B D D B C h89
  have h106 : NC A B D := «lemma:equalanglesNC» D B C A B D h105
  have h107 : EA D C A B C D := «lemma:equalanglessymmetric» B C D D C A h104
  have h108 : NC B C D := «lemma:equalanglesNC» D C A B C D h107
  have h109 : NC D B C := «lemma:equalanglesNC» A B D D B C h89
  have h110 : NC D C A := «lemma:equalanglesNC» B C D D C A h104
  have h111 : EA A B b A B b := «lemma:equalanglesreflexive» A B b h81
  have h112 : NC b B C := «lemma:equalanglesNC» b B C b B C h87
  have h113 : EA b B C b B C := «lemma:equalanglesreflexive» b B C h112
  have h114 : AS A B b b B C A B C := ⟨b, h111, h113, h32⟩
  have h115 : EA b B C A B b := «lemma:equalanglessymmetric» A B b b B C h49
  have h116 : AS b B C b B C A B C := «lemma:anglesumrespectscongruence» A B b b B C A B C b B C b B C h114 h49 h113
  have h117 : AC b B C := «lemma:halfangleisacute» b B C b B C A B C h116 h113
  have h118 : EA D B C b B C := «lemma:equalanglessymmetric» b B C D B C h88
  obtain ⟨f, g, h, h119⟩ := id h117
  have h120 : RR f g h := h119.1
  have h121 : AO b B C f g h := h119.2
  have h122 : AO D B C f g h := «lemma:angleorderrespectscongruence2» b B C f g h D B C h121 h118
  have h123 : AC D B C := ⟨f, g, h, h120, h122⟩
  have h124 : NC D B A := («lemma:NCorder» A B D h106).2.2.2.2
  have h125 : EA D B A A B D := «lemma:ABCequalsCBA» D B A h124
  have h126 : EA D B A b B C := «lemma:equalanglestransitive» D B A A B D b B C h125 h85
  obtain ⟨i, j, k, h127⟩ := id h117
  have h128 : RR i j k := h127.1
  have h129 : AO b B C i j k := h127.2
  have h130 : AO D B A i j k := «lemma:angleorderrespectscongruence2» b B C i j k D B A h129 h126
  have h131 : AC D B A := ⟨i, j, k, h128, h130⟩
  have h132 : NC C B q := («lemma:NCorder» B C q h91).1
  have h133 : NC C s q := «lemma:NChelper» C B q C s h132 h60 h58 h59
  have h134 : NC s C q := («lemma:NCorder» C s q h133).1
  have h135 : EA s C q s C q := «lemma:equalanglesreflexive» s C q h134
  have h136 : NC C A q := («lemma:NCorder» q C A h99).2.1
  have h137 : NC C t q := «lemma:NChelper» C A q C t h136 h66 h64 h65
  have h138 : NC q C t := («lemma:NCorder» C t q h137).2.2.1
  have h139 : EA q C t q C t := «lemma:equalanglesreflexive» q C t h138
  have h140 : AS s C q q C t s C t := ⟨q, h135, h139, h57⟩
  have h141 : q = q := «cn:equalityreflexive» q
  have h142 : (BE C q q) ∨ (q = q) ∨ (BE C q q) := Or.inr (Or.inl h141)
  have h143 : RA C q q := «lemma:ray4» C q q (Or.inr (Or.inl h141)) h92
  have h144 : EA B C q s C q := «lemma:equalangleshelper» B C q B C q s q h93 h55 h143
  have h145 : EA s C q B C q := «lemma:equalanglessymmetric» B C q s C q h144
  have h146 : EA s C q q C A := «lemma:equalanglestransitive» s C q B C q q C A h145 h52
  have h147 : EA q C A q C t := «lemma:equalangleshelper» q C A q C A q t h100 h143 h56
  have h148 : EA s C q q C t := «lemma:equalanglestransitive» s C q q C A q C t h146 h147
  have h149 : EA q C t s C q := «lemma:equalanglessymmetric» s C q q C t h148
  have h150 : AS q C t q C t s C t := «lemma:anglesumrespectscongruence» s C q q C t s C t q C t q C t h140 h148 h139
  have h151 : AC q C t := «lemma:halfangleisacute» q C t q C t s C t h150 h139
  have h152 : EA D C A q C A := «lemma:equalanglessymmetric» q C A D C A h103
  have h153 : EA D C A q C t := «lemma:equalanglestransitive» D C A q C A q C t h152 h147
  obtain ⟨l, m, n, h154⟩ := id h151
  have h155 : RR l m n := h154.1
  have h156 : AO q C t l m n := h154.2
  have h157 : AO D C A l m n := «lemma:angleorderrespectscongruence2» q C t l m n D C A h156 h153
  have h158 : AC D C A := ⟨l, m, n, h155, h157⟩
  have h159 : NC D C B := («lemma:NCorder» D B C h109).2.2.2.1
  have h160 : EA D C B B C D := «lemma:ABCequalsCBA» D C B h159
  have h161 : EA D C B D C A := «lemma:equalanglestransitive» D C B B C D D C A h160 h104
  have h162 : EA D C B q C t := «lemma:equalanglestransitive» D C B D C A q C t h161 h153
  obtain ⟨d, e, z, h163⟩ := id h151
  have h164 : RR d e z := h163.1
  have h165 : AO q C t d e z := h163.2
  have h166 : AO D C B d e z := «lemma:angleorderrespectscongruence2» q C t d e z D C B h165 h162
  have h167 : AC D C B := ⟨d, e, z, h164, h166⟩
  obtain ⟨F, h168⟩ := «proposition:12» B C D h3 h108
  have h169 : BE B F C := «lemma:footbetween» D F B C h168 h123 h167
  have h170 : NC B A D := («lemma:NCorder» A B D h106).1
  obtain ⟨E, h171⟩ := «proposition:12» B A D h5 h170
  have h172 : RA B A E := «lemma:footonray» D E B A h171 h131
  have h173 : NC C A D := («lemma:NCorder» D C A h110).2.1
  obtain ⟨G, h174⟩ := «proposition:12» C A D h7 h173
  have h175 : RA C A G := «lemma:footonray» D G C A h174 h158
  obtain ⟨u, h176⟩ := id h171
  have h177 : CO B A E := h176.2.1
  have h178 : CO B A u := h176.2.2.1
  have h179 : RR u E D := h176.2.2.2
  have h180 : NE B E := «lemma:raystrict» B A E h172
  have h181 : CO B A B := Or.inr (Or.inl h17)
  have h182 : CO u E B := «lemma:collinear5» B A u E B h5 h178 h177 h181
  have h183 : RR B E D := «lemma:collinearright» u E D B h179 h182 h180
  have h184 : CO B A A := Or.inr (Or.inr (Or.inl h37))
  have h185 : CO u E A := «lemma:collinear5» B A u E A h5 h178 h177 h184
  obtain ⟨v, h186⟩ := id h168
  have h187 : CO B C F := h186.2.1
  have h188 : CO B C v := h186.2.2.1
  have h189 : RR v F D := h186.2.2.2
  have h190 : NE B F := («lemma:betweennotequal» B F C h169).2.1
  have h191 : NE F B := «lemma:inequalitysymmetric» B F h190
  have h192 : CO v F B := «lemma:collinear5» B C v F B h3 h188 h187 h24
  have h193 : RR B F D := «lemma:collinearright» v F D B h189 h192 h190
  have h194 : CO B C C := Or.inr (Or.inr (Or.inl h45))
  have h195 : NE F C := («lemma:betweennotequal» B F C h169).1
  have h196 : NE C F := «lemma:inequalitysymmetric» F C h195
  have h197 : CO v F C := «lemma:collinear5» B C v F C h3 h188 h187 h194
  have h198 : RR C F D := «lemma:collinearright» v F D C h189 h197 h196
  obtain ⟨w, h199⟩ := id h174
  have h200 : CO C A G := h199.2.1
  have h201 : CO C A w := h199.2.2.1
  have h202 : RR w G D := h199.2.2.2
  have h203 : NE C G := «lemma:raystrict» C A G h175
  have h204 : CO C A C := Or.inr (Or.inl h45)
  have h205 : CO w G C := «lemma:collinear5» C A w G C h7 h201 h200 h204
  have h206 : RR C G D := «lemma:collinearright» w G D C h202 h205 h203
  have h207 : CO C A A := Or.inr (Or.inr (Or.inl h37))
  have h208 : CO w G A := «lemma:collinear5» C A w G A h7 h201 h200 h207
  have h209 : NE B D := («lemma:NCdistinct» A B D h106).2.1
  have h210 : D = D := «cn:equalityreflexive» D
  have h211 : (BE B D D) ∨ (D = D) ∨ (BE B D D) := Or.inr (Or.inl h210)
  have h212 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h210)) h209
  have h213 : EA D B A D B A := «lemma:equalanglesreflexive» D B A h124
  have h214 : EA D B A D B E := «lemma:equalangleshelper» D B A D B A D E h213 h212 h172
  have h215 : EA D B E D B A := «lemma:equalanglessymmetric» D B A D B E h214
  have h216 : EA D B E A B D := «lemma:equalanglestransitive» D B E D B A A B D h215 h125
  have h217 : EA D B E D B C := «lemma:equalanglestransitive» D B E A B D D B C h216 h89
  have h218 : (BE B F C) ∨ (F = C) ∨ (BE B C F) := Or.inl h169
  have h219 : RA B C F := «lemma:ray4» B F C (Or.inl h169) h3
  have h220 : EA D B C D B C := «lemma:equalanglesreflexive» D B C h109
  have h221 : EA D B C D B F := «lemma:equalangleshelper» D B C D B C D F h220 h212 h219
  have h222 : EA D B E D B F := «lemma:equalanglestransitive» D B E D B C D B F h217 h221
  have h223 : EA B E D B F D := «lemma:Euclid4» B E D B F D h183 h193
  have h224 : NC B E D := «lemma:rightangleNC» B E D h183
  have h225 : NC D B E := («lemma:NCorder» B E D h224).2.2.1
  have h226 : TR D B E := h225
  have h227 : NC B F D := «lemma:rightangleNC» B F D h193
  have h228 : NC D B F := («lemma:NCorder» B F D h227).2.2.1
  have h229 : TR D B F := h228
  have h230 : EE D B D B := «cn:congruencereflexive» D B
  have h231 : (EE B E B F) ∧ (EE D E D F) ∧ (EA B D E B D F) := «proposition:26B» D B E D B F h226 h229 h222 h223 h230
  have h232 : EE D E D F := h231.2.1
  have h233 : NE C D := («lemma:NCdistinct» B C D h108).2.1
  have h234 : (BE C D D) ∨ (D = D) ∨ (BE C D D) := Or.inr (Or.inl h210)
  have h235 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h210)) h233
  have h236 : BE C F B := «axiom:betweennesssymmetry» B F C h169
  have h237 : (BE C F B) ∨ (F = B) ∨ (BE C B F) := Or.inl h236
  have h238 : RA C B F := «lemma:ray4» C F B (Or.inl h236) h6
  have h239 : EA D C B D C B := «lemma:equalanglesreflexive» D C B h159
  have h240 : EA D C B D C F := «lemma:equalangleshelper» D C B D C B D F h239 h235 h238
  have h241 : EA D C F D C B := «lemma:equalanglessymmetric» D C B D C F h240
  have h242 : EA D C F D C A := «lemma:equalanglestransitive» D C F D C B D C A h241 h161
  have h243 : EA D C A D C A := «lemma:equalanglesreflexive» D C A h110
  have h244 : EA D C A D C G := «lemma:equalangleshelper» D C A D C A D G h243 h235 h175
  have h245 : EA D C F D C G := «lemma:equalanglestransitive» D C F D C A D C G h242 h244
  have h246 : EA C F D C G D := «lemma:Euclid4» C F D C G D h198 h206
  have h247 : NC C F D := «lemma:rightangleNC» C F D h198
  have h248 : NC D C F := («lemma:NCorder» C F D h247).2.2.1
  have h249 : TR D C F := h248
  have h250 : NC C G D := «lemma:rightangleNC» C G D h206
  have h251 : NC D C G := («lemma:NCorder» C G D h250).2.2.1
  have h252 : TR D C G := h251
  have h253 : EE D C D C := «cn:congruencereflexive» D C
  have h254 : (EE C F C G) ∧ (EE D F D G) ∧ (EA C D F C D G) := «proposition:26B» D C F D C G h249 h252 h245 h246 h253
  have h255 : EE D F D G := h254.2.1
  have h256 : EE D E D G := «lemma:congruencetransitive» D E D F D G h232 h255
  have h257 : EE D G D E := «lemma:congruencesymmetric» D E D G h256
  have h258 : NC E D B := («lemma:NCorder» B E D h224).2.1
  have h259 : NE D E := («lemma:NCdistinct» D B E h225).2.2.1
  obtain ⟨J, h260⟩ := «postulate:Euclid3» D E h259
  have h261 : EE D E D E := «cn:congruencereflexive» D E
  have h262 : ON E J := ⟨D, E, D, h260, h261, h259⟩
  have h263 : EE D F D E := «lemma:congruencesymmetric» D E D F h232
  have h264 : ON F J := ⟨D, E, D, h260, h263, h259⟩
  have h265 : ON G J := ⟨D, E, D, h260, h257, h259⟩
  have h266 : NC D A B := («lemma:NCorder» A B D h106).2.2.1
  have h267 : EA B A D B A D := «lemma:equalanglesreflexive» B A D h170
  have h268 : CO A b C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
  have h269 : CO C A b := («lemma:collinearorder» A b C h268).2.2.1
  have h270 : NE A b := («lemma:betweennotequal» A b C h32).2.1
  have h271 : NE b A := «lemma:inequalitysymmetric» A b h270
  have h272 : NC b A D := «lemma:NChelper» C A D b A h173 h269 h207 h271
  have h273 : NC D A b := («lemma:NCorder» b A D h272).2.2.2.2
  have h274 : EA D A b D A b := «lemma:equalanglesreflexive» D A b h273
  have h275 : AS B A D D A b B A b := ⟨D, h267, h274, h77⟩
  have h276 : (BE A b C) ∨ (b = C) ∨ (BE A C b) := Or.inl h32
  have h277 : RA A C b := «lemma:ray4» A b C (Or.inl h32) h4
  have h278 : RA A b C := «lemma:ray5» A C b h277
  have h279 : NC C A B := («lemma:NCorder» B C A h50).2.1
  have h280 : NC b A B := «lemma:NChelper» C A B b A h279 h269 h207 h271
  have h281 : NC B A b := («lemma:NCorder» A B b h81).1
  have h282 : EA B A b B A b := «lemma:equalanglesreflexive» B A b h281
  have h283 : (BE A B B) ∨ (B = B) ∨ (BE A B B) := Or.inr (Or.inl h17)
  have h284 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl h17)) h2
  have h285 : EA B A b B A C := «lemma:equalangleshelper» B A b B A b B C h282 h284 h278
  have h286 : NE A D := («lemma:NCdistinct» b A D h272).2.1
  have h287 : (BE A D D) ∨ (D = D) ∨ (BE A D D) := Or.inr (Or.inl h210)
  have h288 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h210)) h286
  have h289 : EA D A b D A C := «lemma:equalangleshelper» D A b D A b D C h274 h288 h278
  have h290 : AS B A D D A C B A b := «lemma:anglesumrespectscongruence» B A D D A b B A b B A D D A C h275 h267 h289
  have h291 : AS B A D D A C B A C := «lemma:anglesumcongruence» B A D D A C B A b B A C h290 h285
  have h292 : NC D A C := («lemma:NCorder» D C A h110).2.2.2.1
  have h293 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
  have h464 : BE B E A := by
    rcases h293 with h295 | h297 | h351
    · exact h295
    · have h298 : E = A := «lemma:equalitysymmetric» A E h297
      have h299 : RR B A D := by subst h297; exact h183
      have h300 : EE D A D G := by subst h297; exact h256
      have h301 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
      have h349 : BE B E A := by
        rcases h301 with h303 | h315 | h338
        · have h313 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h304
              have h305 : NE G A := («lemma:betweennotequal» C G A h303).1
              have h306 : NE A G := «lemma:inequalitysymmetric» G A h305
              have h307 : RR A G D := «lemma:collinearright» w G D A h202 h208 h306
              have h308 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h307
              have h309 : LT G D A D := h308.2
              have h310 : EE A D G D := («lemma:congruenceflip» D A D G h300).1
              have h311 : LT G D G D := «lemma:lessthancongruence» G D A D G D h309 h310
              have h312 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h311
              exact h312 h311
            exact Classical.byContradiction hf
          exact h313
        · have h336 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h316
              have h317 : G = A := «lemma:equalitysymmetric» A G h315
              have h318 : RR C A D := by subst h315; exact h206
              obtain ⟨a, h319⟩ := «lemma:extension» B A B A h5 h5
              have h320 : BE B A a := h319.1
              have h321 : CO B A a := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h320))))
              have h322 : NE A a := («lemma:betweennotequal» B A a h320).1
              have h323 : NE a A := «lemma:inequalitysymmetric» A a h322
              have h324 : RR a A D := «lemma:collinearright» B A D a h299 h321 h323
              have h325 : NC a A D := «lemma:rightangleNC» a A D h324
              have h326 : NC D A a := («lemma:NCorder» a A D h325).2.2.2.2
              have h327 : RT a A D D A B := «proposition:13» B A a D h320 h326
              have h328 : RR D A C := «lemma:8.2» C A D h318
              have h329 : EA a A D D A C := «lemma:Euclid4» a A D D A C h324 h328
              have h330 : RT D A C D A B := «lemma:RTcongruence» a A D D A B D A C h327 h329
              have h331 : RT D A B D A C := «lemma:RTsymmetric» D A C D A B h330
              have h332 : EA D A B B A D := «lemma:ABCequalsCBA» D A B h266
              have h333 : RT B A D D A C := «lemma:RTcongruence» D A B D A C B A D h331 h332
              have h334 : AO D A C D A C := «lemma:fivehelper» B A D D A C B A C D A C h291 h333
              have h335 : ¬(AO D A C D A C) := «lemma:angletrichotomy» D A C D A C h334
              exact h335 h334
            exact Classical.byContradiction hf
          exact h336
        · have h347 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h339
              have h340 : NE A G := («lemma:betweennotequal» C A G h338).1
              have h341 : RR A G D := «lemma:collinearright» w G D A h202 h208 h340
              have h342 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h341
              have h343 : LT G D A D := h342.2
              have h344 : EE A D G D := («lemma:congruenceflip» D A D G h300).1
              have h345 : LT G D G D := «lemma:lessthancongruence» G D A D G D h343 h344
              have h346 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h345
              exact h346 h345
            exact Classical.byContradiction hf
          exact h347
      exact h349
    · have h352 : NE A E := («lemma:betweennotequal» B A E h351).1
      have h353 : RR A E D := «lemma:collinearright» u E D A h179 h185 h352
      have h354 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h353
      have h355 : LT E D A D := h354.2
      have h356 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
      have h462 : BE B E A := by
        rcases h356 with h358 | h396 | h406
        · have h394 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h359
              have h360 : NE G A := («lemma:betweennotequal» C G A h358).1
              have h361 : NE A G := «lemma:inequalitysymmetric» G A h360
              have h362 : RR A G D := «lemma:collinearright» w G D A h202 h208 h361
              have h363 : RR D E A := «lemma:8.2» A E D h353
              have h364 : RR D G A := «lemma:8.2» A G D h362
              have h365 : EE D A D A := «cn:congruencereflexive» D A
              have h366 : EE E A G A := «lemma:hypotenuseleg» D E A D G A h363 h364 h365 h256
              have h367 : EE A E A G := («lemma:congruenceflip» E A G A h366).1
              have h368 : NC A E D := «lemma:rightangleNC» A E D h353
              have h369 : TR A E D := h368
              have h370 : NC A G D := «lemma:rightangleNC» A G D h362
              have h371 : TR A G D := h370
              have h372 : EE A D A D := «cn:congruencereflexive» A D
              have h373 : EE E D G D := («lemma:congruenceflip» D E D G h256).1
              have h374 : EA E A D G A D := («proposition:08» A E D A G D h369 h371 h367 h372 h373).1
              have h375 : NC D A E := («lemma:NCorder» A E D h368).2.2.1
              have h376 : RT E A D D A B := «proposition:13» B A E D h351 h375
              have h377 : BE A G C := «axiom:betweennesssymmetry» C G A h358
              have h378 : (BE A G C) ∨ (G = C) ∨ (BE A C G) := Or.inl h377
              have h379 : RA A C G := «lemma:ray4» A G C (Or.inl h377) h4
              have h380 : EA D A C D A C := «lemma:equalanglesreflexive» D A C h292
              have h381 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h210)) h286
              have h382 : EA D A C D A G := «lemma:equalangleshelper» D A C D A C D G h380 h381 h379
              have h383 : NC G A D := («lemma:NCorder» A G D h370).1
              have h384 : EA G A D D A G := «lemma:ABCequalsCBA» G A D h383
              have h385 : EA E A D D A G := «lemma:equalanglestransitive» E A D G A D D A G h374 h384
              have h386 : EA D A G D A C := «lemma:equalanglessymmetric» D A C D A G h382
              have h387 : EA E A D D A C := «lemma:equalanglestransitive» E A D D A G D A C h385 h386
              have h388 : RT D A C D A B := «lemma:RTcongruence» E A D D A B D A C h376 h387
              have h389 : RT D A B D A C := «lemma:RTsymmetric» D A C D A B h388
              have h390 : EA D A B B A D := «lemma:ABCequalsCBA» D A B h266
              have h391 : RT B A D D A C := «lemma:RTcongruence» D A B D A C B A D h389 h390
              have h392 : AO D A C D A C := «lemma:fivehelper» B A D D A C B A C D A C h291 h391
              have h393 : ¬(AO D A C D A C) := «lemma:angletrichotomy» D A C D A C h392
              exact h393 h392
            exact Classical.byContradiction hf
          exact h394
        · have h404 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h397
              have h398 : G = A := «lemma:equalitysymmetric» A G h396
              have h399 : EE D E D A := by subst h396; exact h256
              have h400 : EE E D A D := («lemma:congruenceflip» D E D A h399).1
              have h401 : EE A D E D := «lemma:congruencesymmetric» E D A D h400
              have h402 : LT E D E D := «lemma:lessthancongruence» E D A D E D h355 h401
              have h403 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h402
              exact h403 h402
            exact Classical.byContradiction hf
          exact h404
        · have h460 : BE B E A := by
            have hf : (¬(BE B E A)) → False := by
              intro h407
              have h408 : NE A G := («lemma:betweennotequal» C A G h406).1
              have h409 : RR A G D := «lemma:collinearright» w G D A h202 h208 h408
              have h410 : RR D E A := «lemma:8.2» A E D h353
              have h411 : RR D G A := «lemma:8.2» A G D h409
              have h412 : EE D A D A := «cn:congruencereflexive» D A
              have h413 : EE E A G A := «lemma:hypotenuseleg» D E A D G A h410 h411 h412 h256
              have h414 : EE A E A G := («lemma:congruenceflip» E A G A h413).1
              have h415 : NC A E D := «lemma:rightangleNC» A E D h353
              have h416 : TR A E D := h415
              have h417 : NC A G D := «lemma:rightangleNC» A G D h409
              have h418 : TR A G D := h417
              have h419 : EE A D A D := «cn:congruencereflexive» A D
              have h420 : EE E D G D := («lemma:congruenceflip» D E D G h256).1
              have h421 : EA E A D G A D := («proposition:08» A E D A G D h416 h418 h414 h419 h420).1
              have h422 : NC D A E := («lemma:NCorder» A E D h415).2.2.1
              have h423 : RT E A D D A B := «proposition:13» B A E D h351 h422
              have h424 : NC D A G := («lemma:NCorder» A G D h417).2.2.1
              have h425 : RT G A D D A C := «proposition:13» C A G D h406 h424
              have h426 : EA D A B D A C := («lemma:supplements2» E A D D A B G A D D A C h423 h421 h425).1
              have h427 : RT D A B E A D := «lemma:RTsymmetric» E A D D A B h423
              have h428 : EA D A B B A D := «lemma:ABCequalsCBA» D A B h266
              have h429 : RT B A D E A D := «lemma:RTcongruence» D A B E A D B A D h427 h428
              have h430 : AO D A C E A D := «lemma:fivehelper» B A D D A C B A C E A D h291 h429
              have h431 : AO D A B E A D := «lemma:angleorderrespectscongruence2» D A C E A D D A B h430 h426
              have h432 : (AC E A D) ∧ (AC E D A) ∧ (AC D A E) ∧ (AC A D E) := «lemma:anglesofrightareacute» A E D h353
              have h433 : AC E A D := h432.1
              obtain ⟨H, I, K, h434⟩ := id h433
              have h435 : RR H I K := h434.1
              have h436 : AO E A D H I K := h434.2
              have h437 : NC H I K := «lemma:rightangleNC» H I K h435
              have h438 : NE H I := («lemma:NCdistinct» H I K h437).1
              obtain ⟨L, h439⟩ := «lemma:extension» H I H I h438 h438
              have h440 : BE H I L := h439.1
              have h441 : NE I K := («lemma:NCdistinct» H I K h437).2.1
              have h442 : K = K := «cn:equalityreflexive» K
              have h443 : (BE I K K) ∨ (K = K) ∨ (BE I K K) := Or.inr (Or.inl h442)
              have h444 : RA I K K := «lemma:ray4» I K K (Or.inr (Or.inl h442)) h441
              have h445 : SU H I K K L := ⟨h444, h440⟩
              have h446 : BE E A B := «axiom:betweennesssymmetry» B A E h351
              have h447 : SU E A D D B := ⟨h288, h446⟩
              have h448 : AO K I L D A B := «lemma:supplementinequality» H I K K L E A D D B h445 h447 h436
              have h449 : AO K I L E A D := «lemma:angleordertransitive» K I L D A B E A D h448 h431
              have h450 : AO K I L H I K := «lemma:angleordertransitive» K I L E A D H I K h449 h436
              have h451 : CO H I L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h440))))
              have h452 : NE I L := («lemma:betweennotequal» H I L h440).1
              have h453 : NE L I := «lemma:inequalitysymmetric» I L h452
              have h454 : RR L I K := «lemma:collinearright» H I K L h435 h451 h453
              have h455 : RR K I L := «lemma:8.2» L I K h454
              have h456 : EA H I K K I L := «lemma:Euclid4» H I K K I L h435 h455
              have h457 : EA K I L H I K := «lemma:equalanglessymmetric» H I K K I L h456
              have h458 : AO K I L K I L := «lemma:angleorderrespectscongruence» K I L H I K K I L h450 h457
              have h459 : ¬(AO K I L K I L) := «lemma:angletrichotomy» K I L K I L h458
              exact h459 h458
            exact Classical.byContradiction hf
          exact h460
      exact h462
  have h465 : AS D A C B A D B A C := («lemma:anglesumcommutative» B A D D A C B A C h291).2
  have h466 : EA B A C C A B := «lemma:ABCequalsCBA» B A C h19
  have h467 : AS D A C B A D C A B := «lemma:anglesumcongruence» D A C B A D B A C C A B h465 h466
  have h468 : EA D A C C A D := «lemma:ABCequalsCBA» D A C h292
  have h469 : EA B A D D A B := «lemma:ABCequalsCBA» B A D h170
  have h470 : AS C A D D A B C A B := «lemma:anglesumrespectscongruence» D A C B A D C A B C A D D A B h467 h468 h469
  have h471 : (BE C G A) ∨ (A = G) ∨ (BE C A G) := «lemma:ray1» C A G h175
  have h642 : BE C G A := by
    rcases h471 with h473 | h475 | h529
    · exact h473
    · have h476 : G = A := «lemma:equalitysymmetric» A G h475
      have h477 : RR C A D := by subst h475; exact h206
      have h478 : EE D A D E := by subst h475; exact h257
      have h479 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
      have h527 : BE C G A := by
        rcases h293 with h481 | h493 | h516
        · have h491 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h482
              have h483 : NE E A := («lemma:betweennotequal» B E A h481).1
              have h484 : NE A E := «lemma:inequalitysymmetric» E A h483
              have h485 : RR A E D := «lemma:collinearright» u E D A h179 h185 h484
              have h486 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h485
              have h487 : LT E D A D := h486.2
              have h488 : EE A D E D := («lemma:congruenceflip» D A D E h478).1
              have h489 : LT E D E D := «lemma:lessthancongruence» E D A D E D h487 h488
              have h490 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h489
              exact h490 h489
            exact Classical.byContradiction hf
          exact h491
        · have h514 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h494
              have h495 : E = A := «lemma:equalitysymmetric» A E h493
              have h496 : RR B A D := by subst h493; exact h183
              obtain ⟨c, h497⟩ := «lemma:extension» C A C A h7 h7
              have h498 : BE C A c := h497.1
              have h499 : CO C A c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h498))))
              have h500 : NE A c := («lemma:betweennotequal» C A c h498).1
              have h501 : NE c A := «lemma:inequalitysymmetric» A c h500
              have h502 : RR c A D := «lemma:collinearright» C A D c h477 h499 h501
              have h503 : NC c A D := «lemma:rightangleNC» c A D h502
              have h504 : NC D A c := («lemma:NCorder» c A D h503).2.2.2.2
              have h505 : RT c A D D A C := «proposition:13» C A c D h498 h504
              have h506 : RR D A B := «lemma:8.2» B A D h496
              have h507 : EA c A D D A B := «lemma:Euclid4» c A D D A B h502 h506
              have h508 : RT D A B D A C := «lemma:RTcongruence» c A D D A C D A B h505 h507
              have h509 : RT D A C D A B := «lemma:RTsymmetric» D A B D A C h508
              have h510 : EA D A C C A D := «lemma:ABCequalsCBA» D A C h292
              have h511 : RT C A D D A B := «lemma:RTcongruence» D A C D A B C A D h509 h510
              have h512 : AO D A B D A B := «lemma:fivehelper» C A D D A B C A B D A B h470 h511
              have h513 : ¬(AO D A B D A B) := «lemma:angletrichotomy» D A B D A B h512
              exact h513 h512
            exact Classical.byContradiction hf
          exact h514
        · have h525 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h517
              have h518 : NE A E := («lemma:betweennotequal» B A E h516).1
              have h519 : RR A E D := «lemma:collinearright» u E D A h179 h185 h518
              have h520 : (LT A E A D) ∧ (LT E D A D) := «lemma:legsmallerhypotenuse» A E D h519
              have h521 : LT E D A D := h520.2
              have h522 : EE A D E D := («lemma:congruenceflip» D A D E h478).1
              have h523 : LT E D E D := «lemma:lessthancongruence» E D A D E D h521 h522
              have h524 : ¬(LT E D E D) := «lemma:trichotomy2» E D E D h523
              exact h524 h523
            exact Classical.byContradiction hf
          exact h525
      exact h527
    · have h530 : NE A G := («lemma:betweennotequal» C A G h529).1
      have h531 : RR A G D := «lemma:collinearright» w G D A h202 h208 h530
      have h532 : (LT A G A D) ∧ (LT G D A D) := «lemma:legsmallerhypotenuse» A G D h531
      have h533 : LT G D A D := h532.2
      have h534 : (BE B E A) ∨ (A = E) ∨ (BE B A E) := «lemma:ray1» B A E h172
      have h640 : BE C G A := by
        rcases h293 with h536 | h574 | h584
        · have h572 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h537
              have h538 : NE E A := («lemma:betweennotequal» B E A h536).1
              have h539 : NE A E := «lemma:inequalitysymmetric» E A h538
              have h540 : RR A E D := «lemma:collinearright» u E D A h179 h185 h539
              have h541 : RR D G A := «lemma:8.2» A G D h531
              have h542 : RR D E A := «lemma:8.2» A E D h540
              have h543 : EE D A D A := «cn:congruencereflexive» D A
              have h544 : EE G A E A := «lemma:hypotenuseleg» D G A D E A h541 h542 h543 h257
              have h545 : EE A G A E := («lemma:congruenceflip» G A E A h544).1
              have h546 : NC A G D := «lemma:rightangleNC» A G D h531
              have h547 : TR A G D := h546
              have h548 : NC A E D := «lemma:rightangleNC» A E D h540
              have h549 : TR A E D := h548
              have h550 : EE A D A D := «cn:congruencereflexive» A D
              have h551 : EE G D E D := («lemma:congruenceflip» D G D E h257).1
              have h552 : EA G A D E A D := («proposition:08» A G D A E D h547 h549 h545 h550 h551).1
              have h553 : NC D A G := («lemma:NCorder» A G D h546).2.2.1
              have h554 : RT G A D D A C := «proposition:13» C A G D h529 h553
              have h555 : BE A E B := «axiom:betweennesssymmetry» B E A h536
              have h556 : (BE A E B) ∨ (E = B) ∨ (BE A B E) := Or.inl h555
              have h557 : RA A B E := «lemma:ray4» A E B (Or.inl h555) h2
              have h558 : EA D A B D A B := «lemma:equalanglesreflexive» D A B h266
              have h559 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h210)) h286
              have h560 : EA D A B D A E := «lemma:equalangleshelper» D A B D A B D E h558 h559 h557
              have h561 : NC E A D := («lemma:NCorder» A E D h548).1
              have h562 : EA E A D D A E := «lemma:ABCequalsCBA» E A D h561
              have h563 : EA G A D D A E := «lemma:equalanglestransitive» G A D E A D D A E h552 h562
              have h564 : EA D A E D A B := «lemma:equalanglessymmetric» D A B D A E h560
              have h565 : EA G A D D A B := «lemma:equalanglestransitive» G A D D A E D A B h563 h564
              have h566 : RT D A B D A C := «lemma:RTcongruence» G A D D A C D A B h554 h565
              have h567 : RT D A C D A B := «lemma:RTsymmetric» D A B D A C h566
              have h568 : EA D A C C A D := «lemma:ABCequalsCBA» D A C h292
              have h569 : RT C A D D A B := «lemma:RTcongruence» D A C D A B C A D h567 h568
              have h570 : AO D A B D A B := «lemma:fivehelper» C A D D A B C A B D A B h470 h569
              have h571 : ¬(AO D A B D A B) := «lemma:angletrichotomy» D A B D A B h570
              exact h571 h570
            exact Classical.byContradiction hf
          exact h572
        · have h582 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h575
              have h576 : E = A := «lemma:equalitysymmetric» A E h574
              have h577 : EE D G D A := by subst h574; exact h257
              have h578 : EE G D A D := («lemma:congruenceflip» D G D A h577).1
              have h579 : EE A D G D := «lemma:congruencesymmetric» G D A D h578
              have h580 : LT G D G D := «lemma:lessthancongruence» G D A D G D h533 h579
              have h581 : ¬(LT G D G D) := «lemma:trichotomy2» G D G D h580
              exact h581 h580
            exact Classical.byContradiction hf
          exact h582
        · have h638 : BE C G A := by
            have hf : (¬(BE C G A)) → False := by
              intro h585
              have h586 : NE A E := («lemma:betweennotequal» B A E h584).1
              have h587 : RR A E D := «lemma:collinearright» u E D A h179 h185 h586
              have h588 : RR D G A := «lemma:8.2» A G D h531
              have h589 : RR D E A := «lemma:8.2» A E D h587
              have h590 : EE D A D A := «cn:congruencereflexive» D A
              have h591 : EE G A E A := «lemma:hypotenuseleg» D G A D E A h588 h589 h590 h257
              have h592 : EE A G A E := («lemma:congruenceflip» G A E A h591).1
              have h593 : NC A G D := «lemma:rightangleNC» A G D h531
              have h594 : TR A G D := h593
              have h595 : NC A E D := «lemma:rightangleNC» A E D h587
              have h596 : TR A E D := h595
              have h597 : EE A D A D := «cn:congruencereflexive» A D
              have h598 : EE G D E D := («lemma:congruenceflip» D G D E h257).1
              have h599 : EA G A D E A D := («proposition:08» A G D A E D h594 h596 h592 h597 h598).1
              have h600 : NC D A G := («lemma:NCorder» A G D h593).2.2.1
              have h601 : RT G A D D A C := «proposition:13» C A G D h529 h600
              have h602 : NC D A E := («lemma:NCorder» A E D h595).2.2.1
              have h603 : RT E A D D A B := «proposition:13» B A E D h584 h602
              have h604 : EA D A C D A B := («lemma:supplements2» G A D D A C E A D D A B h601 h599 h603).1
              have h605 : RT D A C G A D := «lemma:RTsymmetric» G A D D A C h601
              have h606 : EA D A C C A D := «lemma:ABCequalsCBA» D A C h292
              have h607 : RT C A D G A D := «lemma:RTcongruence» D A C G A D C A D h605 h606
              have h608 : AO D A B G A D := «lemma:fivehelper» C A D D A B C A B G A D h470 h607
              have h609 : AO D A C G A D := «lemma:angleorderrespectscongruence2» D A B G A D D A C h608 h604
              have h610 : (AC G A D) ∧ (AC G D A) ∧ (AC D A G) ∧ (AC A D G) := «lemma:anglesofrightareacute» A G D h531
              have h611 : AC G A D := h610.1
              obtain ⟨M, N, O, h612⟩ := id h611
              have h613 : RR M N O := h612.1
              have h614 : AO G A D M N O := h612.2
              have h615 : NC M N O := «lemma:rightangleNC» M N O h613
              have h616 : NE M N := («lemma:NCdistinct» M N O h615).1
              obtain ⟨P, h617⟩ := «lemma:extension» M N M N h616 h616
              have h618 : BE M N P := h617.1
              have h619 : NE N O := («lemma:NCdistinct» M N O h615).2.1
              have h620 : O = O := «cn:equalityreflexive» O
              have h621 : (BE N O O) ∨ (O = O) ∨ (BE N O O) := Or.inr (Or.inl h620)
              have h622 : RA N O O := «lemma:ray4» N O O (Or.inr (Or.inl h620)) h619
              have h623 : SU M N O O P := ⟨h622, h618⟩
              have h624 : BE G A C := «axiom:betweennesssymmetry» C A G h529
              have h625 : SU G A D D C := ⟨h288, h624⟩
              have h626 : AO O N P D A C := «lemma:supplementinequality» M N O O P G A D D C h623 h625 h614
              have h627 : AO O N P G A D := «lemma:angleordertransitive» O N P D A C G A D h626 h609
              have h628 : AO O N P M N O := «lemma:angleordertransitive» O N P G A D M N O h627 h614
              have h629 : CO M N P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h618))))
              have h630 : NE N P := («lemma:betweennotequal» M N P h618).1
              have h631 : NE P N := «lemma:inequalitysymmetric» N P h630
              have h632 : RR P N O := «lemma:collinearright» M N O P h613 h629 h631
              have h633 : RR O N P := «lemma:8.2» P N O h632
              have h634 : EA M N O O N P := «lemma:Euclid4» M N O O N P h613 h633
              have h635 : EA O N P M N O := «lemma:equalanglessymmetric» M N O O N P h634
              have h636 : AO O N P O N P := «lemma:angleorderrespectscongruence» O N P M N O O N P h628 h635
              have h637 : ¬(AO O N P O N P) := «lemma:angletrichotomy» O N P O N P h636
              exact h637 h636
            exact Classical.byContradiction hf
          exact h638
      exact h640
  have h643 : BE A E B := «axiom:betweennesssymmetry» B E A h464
  have h644 : NE E A := («lemma:betweennotequal» B E A h464).1
  have h645 : NE A E := «lemma:inequalitysymmetric» E A h644
  have h646 : RR A E D := «lemma:collinearright» u E D A h179 h185 h645
  have h647 : TA A B J E := «lemma:III.16C» J D D E E A B h260 h262 h643 h646
  have h648 : TA B C J F := «lemma:III.16C» J D D E F B C h260 h264 h169 h193
  have h649 : TA C A J G := «lemma:III.16C» J D D E G C A h260 h265 h642 h206
  have h650 : (CI J D D E) ∧ (TA A B J E) ∧ (TA B C J F) ∧ (TA C A J G) ∧ (BE A E B) ∧ (BE B F C) ∧ (BE C G A) := ⟨h260, h647, h648, h649, h643, h169, h642⟩
  exact ⟨J, D, E, F, G, h650⟩

end Euclid
