import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossbar2
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_legsmallerhypotenuse
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthantransitive
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_trichotomy2
import EuclidLean.Prop04
import EuclidLean.Prop05
import EuclidLean.Prop08
import EuclidLean.Prop10
import EuclidLean.PropIV_5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:IV.13A» (A B C D E : 𝕄) (h1 : EE A B B C) (h2 : EE B C C D) (h3 : EE C D D E) (h4 : EE D E E A) (h5 : EA E A B A B C) (h6 : EA A B C B C D) (h7 : EA B C D C D E) (h8 : EA C D E D E A) (h9 : SS A D B C) (h10 : SS E B D C) :
    ∃ X, (NE X B) ∧ (EE X B X A) ∧ (EE X B X C) ∧ (EE X B X D) ∧ (EE X B X E) := by
  have h11 : NC B C D := «lemma:equalanglesNC» A B C B C D h6
  have h12 : EA B C D A B C := «lemma:equalanglessymmetric» A B C B C D h6
  have h13 : NC A B C := «lemma:equalanglesNC» B C D A B C h12
  have h14 : NC C D E := «lemma:equalanglesNC» B C D C D E h7
  obtain ⟨F, J, h15⟩ := «proposition:IV.5» B C D h11
  have h16 : CI J F F B := h15.1
  have h17 : ON C J := h15.2.1
  have h18 : ON D J := h15.2.2.1
  have h19 : EE F B F C := h15.2.2.2.1
  have h20 : EE F B F D := h15.2.2.2.2
  have h21 : NE F C := «lemma:centernotoncircle» J F F B C h16 h17
  have h22 : NE F D := «lemma:centernotoncircle» J F F B D h16 h18
  have h23 : EE F C F B := «lemma:congruencesymmetric» F B F C h19
  have h24 : EE F C F D := «lemma:congruencetransitive» F C F B F D h23 h20
  have h25 : EE F D F C := «lemma:congruencesymmetric» F C F D h24
  have h26 : NE B D := («lemma:NCdistinct» B C D h11).2.2.1
  obtain ⟨m, h27⟩ := «proposition:10» B D h26
  have h28 : BE B m D := h27.1
  have h29 : EE m B m D := h27.2
  have h30 : EE B m D m := («lemma:congruenceflip» m B m D h29).1
  have h31 : EE B C D C := («lemma:congruenceflip» B C C D h2).2.2
  have h32 : NC B D C := («lemma:NCorder» B C D h11).2.2.2.1
  have h33 : B = B := «cn:equalityreflexive» B
  have h34 : CO B D B := Or.inr (Or.inl h33)
  have h35 : CO B m D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h28))))
  have h36 : CO B D m := («lemma:collinearorder» B m D h35).2.2.2.1
  have h37 : NE B m := («lemma:betweennotequal» B m D h28).2.1
  have h38 : NC B m C := «lemma:NChelper» B D C B m h32 h34 h36 h37
  have h39 : NE m C := («lemma:NCdistinct» B m C h38).2.1
  have h40 : NE C m := «lemma:inequalitysymmetric» m C h39
  have h41 : RR B m C := ⟨D, h28, h30, h31, h39⟩
  have h42 : EE B F D F := («lemma:congruenceflip» F B F D h20).1
  have h53 : CO C m F := by
    have hf : (¬(CO C m F)) → False := by
      intro h43
      have h47 : ¬(m = F) := by
        intro h44
        have h45 : CO C m F := Or.inr (Or.inr (Or.inl h44))
        have h46 : ¬(CO C m F) := h43
        exact h46 h45
      have h48 : NE m F := h47
      have h49 : RR B m F := ⟨D, h28, h30, h42, h48⟩
      have h50 : CO m C F := «lemma:erectedperpendicularunique3» B m C F h41 h49
      have h51 : CO C m F := («lemma:collinearorder» m C F h50).1
      have h52 : ¬(CO C m F) := h43
      exact h52 h51
    exact Classical.byContradiction hf
  have h54 : (C = m) ∨ (C = F) ∨ (m = F) ∨ (BE m C F) ∨ (BE C m F) ∨ (BE C F m) := h53
  have h55 : NE C F := «lemma:inequalitysymmetric» F C h21
  have h97 : RA C m F := by
    rcases h54 with h57 | h63 | h69 | h74 | h89 | h93
    · have h61 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h58
          have h59 : C = m := h57
          have h60 : NE C m := h40
          exact h60 h57
        exact Classical.byContradiction hf
      exact h61
    · have h67 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h64
          have h65 : C = F := h63
          have h66 : NE C F := h55
          exact h66 h63
        exact Classical.byContradiction hf
      exact h67
    · have h70 : F = m := «lemma:equalitysymmetric» m F h69
      have h71 : (BE C F m) ∨ (F = m) ∨ (BE C m F) := Or.inr (Or.inl h70)
      have h72 : RA C m F := «lemma:ray4» C F m (Or.inr (Or.inl h70)) h40
      exact h72
    · have h87 : RA C m F := by
        have hf : (¬(RA C m F)) → False := by
          intro h75
          have h76 : BE F C m := «axiom:betweennesssymmetry» m C F h74
          have h77 : NE m F := («lemma:betweennotequal» m C F h74).2.2
          have h78 : RR B m F := ⟨D, h28, h30, h42, h77⟩
          have h79 : RR F m B := «lemma:8.2» B m F h78
          have h80 : (LT F m F B) ∧ (LT m B F B) := «lemma:legsmallerhypotenuse» F m B h79
          have h81 : LT F m F B := h80.1
          have h82 : EE F C F C := «cn:congruencereflexive» F C
          have h83 : LT F C F m := ⟨C, h76, h82⟩
          have h84 : LT F C F B := «lemma:lessthantransitive» F C F m F B h83 h81
          have h85 : LT F C F C := «lemma:lessthancongruence» F C F B F C h84 h19
          have h86 : ¬(LT F C F C) := «lemma:trichotomy2» F C F C h85
          exact h86 h85
        exact Classical.byContradiction hf
      exact h87
    · have h90 : (BE C F m) ∨ (F = m) ∨ (BE C m F) := Or.inr (Or.inr (h89))
      have h91 : RA C m F := «lemma:ray4» C F m (Or.inr (Or.inr (h89))) h40
      exact h91
    · have h94 : (BE C F m) ∨ (F = m) ∨ (BE C m F) := Or.inl h93
      have h95 : RA C m F := «lemma:ray4» C F m (Or.inl h93) h40
      exact h95
  have h98 : NC C m B := («lemma:NCorder» B m C h38).2.2.2.2
  have h99 : C = C := «cn:equalityreflexive» C
  have h100 : CO C m C := Or.inr (Or.inl h99)
  have h101 : CO C m F := «lemma:rayimpliescollinear» C m F h97
  have h102 : NC C F B := «lemma:NChelper» C m B C F h98 h100 h101 h55
  have h103 : NC C B F := («lemma:NCorder» C F B h102).2.2.2.1
  have h104 : TR C B F := h103
  have h105 : D = D := «cn:equalityreflexive» D
  have h106 : CO B D D := Or.inr (Or.inr (Or.inl h105))
  have h107 : NE m D := («lemma:betweennotequal» B m D h28).1
  have h108 : NE D m := «lemma:inequalitysymmetric» m D h107
  have h109 : NC D m C := «lemma:NChelper» B D C D m h32 h106 h36 h108
  have h110 : NC C m D := («lemma:NCorder» D m C h109).2.2.2.2
  have h111 : NC C F D := «lemma:NChelper» C m D C F h110 h100 h101 h55
  have h112 : NC C D F := («lemma:NCorder» C F D h111).2.2.2.1
  have h113 : TR C D F := h112
  have h114 : EE C B C D := («lemma:congruenceflip» B C D C h31).1
  have h115 : EE C F C F := «cn:congruencereflexive» C F
  have h116 : (EA B C F D C F) ∧ (EA F B C F D C) ∧ (EA C F B C F D) := «proposition:08» C B F C D F h104 h113 h114 h115 h42
  have h117 : EA B C F D C F := h116.1
  have h118 : NC B C F := («lemma:NCorder» C B F h103).1
  have h119 : EA B C F B C F := «lemma:equalanglesreflexive» B C F h118
  have h120 : NE B C := («lemma:NCdistinct» B C F h118).1
  have h121 : NE C B := «lemma:inequalitysymmetric» B C h120
  have h122 : (BE C B B) ∨ (B = B) ∨ (BE C B B) := Or.inr (Or.inl h33)
  have h123 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h33)) h121
  have h124 : RA C F m := «lemma:ray5» C m F h97
  have h125 : EA B C F B C m := «lemma:equalangleshelper» B C F B C F B m h119 h123 h124
  have h126 : NC F C D := («lemma:NCorder» C F D h111).1
  have h127 : EA F C D F C D := «lemma:equalanglesreflexive» F C D h126
  have h128 : NE C D := («lemma:NCdistinct» C D F h112).1
  have h129 : (BE C D D) ∨ (D = D) ∨ (BE C D D) := Or.inr (Or.inl h105)
  have h130 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h105)) h128
  have h131 : EA F C D m C D := «lemma:equalangleshelper» F C D F C D m D h127 h124 h130
  have h132 : AS B C F F C D B C D := ⟨m, h125, h131, h28⟩
  have h133 : NC D C F := («lemma:NCorder» C D F h112).1
  have h134 : EA D C F F C D := «lemma:ABCequalsCBA» D C F h133
  have h135 : EA B C F F C D := «lemma:equalanglestransitive» B C F D C F F C D h117 h134
  have h136 : DA B C D B C F := «lemma:sumofequalsisdouble» B C F F C D B C D h135 h132
  have h137 : NC F B C := («lemma:NCorder» C F B h102).2.1
  have h138 : TR F B C := h137
  have h139 : EE F B F C := h15.2.2.2.1
  have h140 : IS F B C := ⟨h138, h139⟩
  have h141 : EA F B C F C B := «proposition:05» F B C h140
  have h142 : EA B C F F C B := «lemma:ABCequalsCBA» B C F h118
  have h143 : EA F C B F B C := «lemma:equalanglessymmetric» F B C F C B h141
  have h144 : EA B C F F B C := «lemma:equalanglestransitive» B C F F C B F B C h142 h143
  have h145 : AS B C F B C F B C D := «lemma:doublesum2» B C D B C F h136
  have h146 : AS F B C F B C B C D := «lemma:anglesumrespectscongruence» B C F B C F B C D F B C F B C h145 h144 h144
  have h147 : AS F B C F B C A B C := «lemma:angleaddition2» F B C F B C B C D A B C h146 h12
  have h148 : DA A B C F B C := «lemma:doublesum» F B C A B C h147
  obtain ⟨p, h149⟩ := id h148
  have h150 : BE A p C := h149.2.1
  have h151 : EA A B p F B C := h149.2.2
  have h152 : EA F B C A B p := «lemma:equalanglessymmetric» A B p F B C h151
  have h153 : NC A B C := h13
  have h154 : NE B A := («lemma:NCdistinct» A B C h153).2.2.2.1
  have h155 : NE B C := («lemma:NCdistinct» B C F h118).1
  have h156 : A = A := «cn:equalityreflexive» A
  have h157 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h156)
  have h158 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h156)) h154
  have h159 : (BE B C C) ∨ (C = C) ∨ (BE B C C) := Or.inr (Or.inl h99)
  have h160 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h99)) h155
  have h161 : AO F B C A B C := ⟨A, p, C, h150, h158, h160, h152⟩
  have h162 : NC C B F := («lemma:NCorder» B C F h118).1
  have h163 : EA C B F F B C := «lemma:ABCequalsCBA» C B F h162
  have h164 : AO C B F A B C := «lemma:angleorderrespectscongruence2» F B C A B C C B F h161 h163
  have h165 : NC C B A := («lemma:NCorder» A B C h153).2.2.2.2
  have h166 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h165
  have h167 : AO C B F C B A := «lemma:angleorderrespectscongruence» C B F A B C C B A h164 h166
  have h168 : SS D D B C := «lemma:samesidereflexive» B C D h11
  have h169 : (BE B m D) ∨ (m = D) ∨ (BE B D m) := Or.inl h28
  have h170 : RA B D m := «lemma:ray4» B m D (Or.inl h28) h26
  have h171 : CO B B C := Or.inl h33
  have h172 : SS D m B C := «lemma:sameside2» D D B C B m h168 h171 h170
  have h173 : CO B C C := Or.inr (Or.inr (Or.inl h99))
  have h174 : SS D F B C := «lemma:sameside2» D m B C C F h172 h173 h97
  have h175 : SS A F B C := «lemma:samesidetransitive» A D B C F h9 h174
  have h176 : SS F A B C := («lemma:samesidesymmetric» A F B C h175).1
  obtain ⟨q, h177⟩ := «lemma:crossbar2» C B F A C A h167 h176 h160 h158
  have h178 : BE A q C := h177.1
  have h179 : RA B F q := h177.2
  have h180 : EA C B F C B F := «lemma:equalanglesreflexive» C B F h162
  have h181 : EA C B F C B q := «lemma:equalangleshelper» C B F C B F C q h180 h160 h179
  have h182 : NC A C B := («lemma:NCorder» C B A h165).2.2.1
  have h183 : CO A C A := Or.inr (Or.inl h156)
  have h184 : CO A q C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h178))))
  have h185 : CO A C q := («lemma:collinearorder» A q C h184).2.2.2.1
  have h186 : NE A q := («lemma:betweennotequal» A q C h178).2.1
  have h187 : NC A q B := «lemma:NChelper» A C B A q h182 h183 h185 h186
  have h188 : NC B q A := («lemma:NCorder» A q B h187).2.2.2.2
  have h189 : B = B := «cn:equalityreflexive» B
  have h190 : CO B q B := Or.inr (Or.inl h189)
  have h191 : CO B F q := «lemma:rayimpliescollinear» B F q h179
  have h192 : CO B q F := («lemma:collinearorder» B F q h191).2.2.2.1
  have h193 : NE B F := («lemma:NCdistinct» C B F h162).2.1
  have h194 : NC B F A := «lemma:NChelper» B q A B F h188 h190 h192 h193
  have h195 : NC F B A := («lemma:NCorder» B F A h194).1
  have h196 : EA F B A F B A := «lemma:equalanglesreflexive» F B A h195
  have h197 : EA F B A q B A := «lemma:equalangleshelper» F B A F B A q A h196 h179 h158
  have h198 : BE C q A := «axiom:betweennesssymmetry» A q C h178
  have h199 : AS C B F F B A C B A := ⟨q, h181, h197, h198⟩
  have h200 : EA F B C C B F := «lemma:equalanglessymmetric» C B F F B C h163
  have h201 : AS C B F C B F A B C := «lemma:anglesumrespectscongruence» F B C F B C A B C C B F C B F h147 h200 h200
  have h202 : EA A B C C B A := «lemma:equalanglessymmetric» C B A A B C h166
  have h203 : AS C B F C B F C B A := «lemma:angleaddition2» C B F C B F A B C C B A h201 h202
  have h204 : EA F B A C B F := «lemma:anglesubtraction» C B F F B A C B A C B F h199 h203
  have h205 : EA F B A F B C := «lemma:equalanglestransitive» F B A C B F F B C h204 h163
  have h206 : EE B F B F := «cn:congruencereflexive» B F
  have h207 : EE B A B C := («lemma:congruenceflip» A B B C h1).2.1
  have h208 : (EE F A F C) ∧ (EA B F A B F C) ∧ (EA B A F B C F) := «proposition:04» B F B F A C h206 h207 h205
  have h209 : EE F A F C := h208.1
  have h210 : NC F D C := («lemma:NCorder» C F D h111).2.1
  have h211 : TR F D C := h210
  have h212 : EE F D F C := h25
  have h213 : IS F D C := ⟨h211, h212⟩
  have h214 : EA F D C F C D := «proposition:05» F D C h213
  have h215 : EA F C D F D C := «lemma:equalanglessymmetric» F D C F C D h214
  have h216 : EA B C F F D C := «lemma:equalanglestransitive» B C F F C D F D C h135 h215
  have h217 : EA C D E E D C := «lemma:ABCequalsCBA» C D E h14
  have h218 : EA B C D E D C := «lemma:equalanglestransitive» B C D C D E E D C h7 h217
  have h219 : NC E D C := («lemma:NCorder» C D E h14).2.2.2.2
  have h220 : AS B C F B C F B C D := «lemma:doublesum2» B C D B C F h136
  have h221 : AS F D C F D C B C D := «lemma:anglesumrespectscongruence» B C F B C F B C D F D C F D C h220 h216 h216
  have h222 : AS F D C F D C E D C := «lemma:angleaddition2» F D C F D C B C D E D C h221 h218
  have h223 : DA E D C F D C := «lemma:doublesum» F D C E D C h222
  obtain ⟨r, h224⟩ := id h223
  have h225 : BE E r C := h224.2.1
  have h226 : EA E D r F D C := h224.2.2
  have h227 : EA F D C E D r := «lemma:equalanglessymmetric» E D r F D C h226
  have h228 : NC E D C := h219
  have h229 : NE D E := («lemma:NCdistinct» C D E h14).2.1
  have h230 : NE D C := («lemma:NCdistinct» D C F h133).1
  have h231 : E = E := «cn:equalityreflexive» E
  have h232 : (BE D E E) ∨ (E = E) ∨ (BE D E E) := Or.inr (Or.inl h231)
  have h233 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl h231)) h229
  have h234 : (BE D C C) ∨ (C = C) ∨ (BE D C C) := Or.inr (Or.inl h99)
  have h235 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h99)) h230
  have h236 : AO F D C E D C := ⟨E, r, C, h225, h233, h235, h227⟩
  have h237 : NC C D F := («lemma:NCorder» D C F h133).1
  have h238 : EA C D F F D C := «lemma:ABCequalsCBA» C D F h237
  have h239 : AO C D F E D C := «lemma:angleorderrespectscongruence2» F D C E D C C D F h236 h238
  have h240 : NC C D E := («lemma:NCorder» E D C h228).2.2.2.2
  have h241 : EA C D E E D C := «lemma:ABCequalsCBA» C D E h240
  have h242 : AO C D F C D E := «lemma:angleorderrespectscongruence» C D F E D C C D E h239 h241
  have h243 : NC D C B := («lemma:NCorder» B D C h32).2.1
  have h244 : SS B B D C := «lemma:samesidereflexive» D C B h243
  have h245 : BE D m B := «axiom:betweennesssymmetry» B m D h28
  have h246 : (BE D m B) ∨ (m = B) ∨ (BE D B m) := Or.inl h245
  have h247 : NE D B := «lemma:inequalitysymmetric» B D h26
  have h248 : RA D B m := «lemma:ray4» D m B (Or.inl h245) h247
  have h249 : CO D D C := Or.inl h105
  have h250 : SS B m D C := «lemma:sameside2» B B D C D m h244 h249 h248
  have h251 : CO D C C := Or.inr (Or.inr (Or.inl h99))
  have h252 : SS B F D C := «lemma:sameside2» B m D C C F h250 h251 h97
  have h253 : SS E F D C := «lemma:samesidetransitive» E B D C F h10 h252
  have h254 : SS F E D C := («lemma:samesidesymmetric» E F D C h253).1
  obtain ⟨s, h255⟩ := «lemma:crossbar2» C D F E C E h242 h254 h235 h233
  have h256 : BE E s C := h255.1
  have h257 : RA D F s := h255.2
  have h258 : EA C D F C D F := «lemma:equalanglesreflexive» C D F h237
  have h259 : EA C D F C D s := «lemma:equalangleshelper» C D F C D F C s h258 h235 h257
  have h260 : NC E C D := («lemma:NCorder» C D E h240).2.2.1
  have h261 : CO E C E := Or.inr (Or.inl h231)
  have h262 : CO E s C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h256))))
  have h263 : CO E C s := («lemma:collinearorder» E s C h262).2.2.2.1
  have h264 : NE E s := («lemma:betweennotequal» E s C h256).2.1
  have h265 : NC E s D := «lemma:NChelper» E C D E s h260 h261 h263 h264
  have h266 : NC D s E := («lemma:NCorder» E s D h265).2.2.2.2
  have h267 : D = D := «cn:equalityreflexive» D
  have h268 : CO D s D := Or.inr (Or.inl h267)
  have h269 : CO D F s := «lemma:rayimpliescollinear» D F s h257
  have h270 : CO D s F := («lemma:collinearorder» D F s h269).2.2.2.1
  have h271 : NE D F := («lemma:NCdistinct» C D F h237).2.1
  have h272 : NC D F E := «lemma:NChelper» D s E D F h266 h268 h270 h271
  have h273 : NC F D E := («lemma:NCorder» D F E h272).1
  have h274 : EA F D E F D E := «lemma:equalanglesreflexive» F D E h273
  have h275 : EA F D E s D E := «lemma:equalangleshelper» F D E F D E s E h274 h257 h233
  have h276 : BE C s E := «axiom:betweennesssymmetry» E s C h256
  have h277 : AS C D F F D E C D E := ⟨s, h259, h275, h276⟩
  have h278 : EA F D C C D F := «lemma:equalanglessymmetric» C D F F D C h238
  have h279 : AS C D F C D F E D C := «lemma:anglesumrespectscongruence» F D C F D C E D C C D F C D F h222 h278 h278
  have h280 : EA E D C C D E := «lemma:equalanglessymmetric» C D E E D C h241
  have h281 : AS C D F C D F C D E := «lemma:angleaddition2» C D F C D F E D C C D E h279 h280
  have h282 : EA F D E C D F := «lemma:anglesubtraction» C D F F D E C D E C D F h277 h281
  have h283 : EA F D E F D C := «lemma:equalanglestransitive» F D E C D F F D C h282 h238
  have h284 : EE D F D F := «cn:congruencereflexive» D F
  have h285 : EE D C D E := («lemma:congruenceflip» C D D E h3).2.1
  have h286 : EE D E D C := «lemma:congruencesymmetric» D C D E h285
  have h287 : (EE F E F C) ∧ (EA D F E D F C) ∧ (EA D E F D C F) := «proposition:04» D F D F E C h284 h286 h283
  have h288 : EE F E F C := h287.1
  have h289 : EE F C F A := «lemma:congruencesymmetric» F A F C h209
  have h290 : EE F B F A := «lemma:congruencetransitive» F B F C F A h139 h289
  have h291 : EE F C F E := «lemma:congruencesymmetric» F E F C h288
  have h292 : EE F B F E := «lemma:congruencetransitive» F B F C F E h139 h291
  have h293 : NE F B := «axiom:nocollapse» F C F B h21 h23
  have h294 : (NE F B) ∧ (EE F B F A) ∧ (EE F B F C) ∧ (EE F B F D) ∧ (EE F B F E) := ⟨h293, h290, h19, h20, h292⟩
  exact ⟨F, h294⟩

end Euclid
