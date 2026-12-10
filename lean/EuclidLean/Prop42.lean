import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_PGrotate
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_angletrichotomy2
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_crossbar2
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoffunique
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_sameside2
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplementinequality
import EuclidLean.L_triangletoparallelogram
import EuclidLean.Prop07
import EuclidLean.Prop23C
import EuclidLean.Prop31
import EuclidLean.Prop34
import EuclidLean.Prop38
import EuclidLean.Prop41

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:42» (A B C J D K E : 𝕄) (h1 : TR A B C) (h2 : NC J D K) (h3 : MI B E C) :
    ∃ X Z, (PG X E C Z) ∧ (EF A B E C X E C Z) ∧ (EA C E X J D K) ∧ (CO X Z A) := by
  have h4 : (BE B E C) ∧ (EE B E E C) := h3
  have h5 : BE B E C := h4.1
  have h6 : EE B E E C := h4.2
  have h7 : EE E B E C := («lemma:congruenceflip» B E E C h6).2.1
  have h8 : NC A B C := h1
  have h9 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h10 : NC B C A := («lemma:NCorder» A B C h8).2.1
  have h11 : CO B C E := («lemma:collinearorder» B E C h9).2.2.2.1
  have h12 : C = C := «cn:equalityreflexive» C
  have h13 : CO B C C := Or.inr (Or.inr (Or.inl h12))
  have h14 : NE E C := («lemma:betweennotequal» B E C h5).1
  have h15 : NC E C A := «lemma:NChelper» B C A E C h10 h11 h13 h14
  obtain ⟨f, c, h16⟩ := «proposition:23C» E C J D K A h14 h2 h15
  have h17 : SS f A E C := h16.2.2
  have h18 : NC B C A := («lemma:NCorder» A B C h8).2.1
  obtain ⟨P, Q, M, h19⟩ := «proposition:31» B E C A h5 h18
  have h20 : BE P A Q := h19.1
  have h21 : EA P A E A E C := h19.2.2.2.2.1
  have h22 : BE P M C := h19.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h23 : BE A M E := h19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h24 : EE P M M C := h19.2.2.2.2.2.2.2.2.2.2.2.1
  have h25 : EE A M M E := h19.2.2.2.2.2.2.2.2.2.2.1
  have h26 : EE B M M Q := h19.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h27 : EA A E C P A E := «lemma:equalanglessymmetric» P A E A E C h21
  have h28 : NC P A E := «lemma:equalanglesNC» A E C P A E h27
  have h29 : NC E A P := («lemma:NCorder» P A E h28).2.2.2.2
  have h30 : SS A f E C := («lemma:samesidesymmetric» f A E C h17).1
  have h31 : NC B C A := («lemma:NCorder» A B C h8).2.1
  have h32 : CO B C E := («lemma:collinearorder» B E C h9).2.2.2.1
  have h33 : B = B := «cn:equalityreflexive» B
  have h34 : A = A := «cn:equalityreflexive» A
  have h35 : CO B C B := Or.inr (Or.inl h33)
  have h36 : NE B E := («lemma:betweennotequal» B E C h5).2.1
  have h37 : NC B E A := «lemma:NChelper» B C A B E h31 h35 h32 h36
  have h38 : C = C := «cn:equalityreflexive» C
  have h39 : CO B C C := Or.inr (Or.inr (Or.inl h38))
  have h40 : NE E C := («lemma:betweennotequal» B E C h5).1
  have h41 : NE C E := «lemma:inequalitysymmetric» E C h40
  have h42 : NC C E A := «lemma:NChelper» B C A C E h31 h39 h32 h41
  have h43 : NE E A := («lemma:NCdistinct» E A P h29).1
  have h194 : ME E f P Q := by
    have hf : (¬(ME E f P Q)) → False := by
      intro h45
      have h80 : ¬(AO C E f C E A) := by
        intro h46
        have h47 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl h38)) h40
        have h48 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h34)) h43
        obtain ⟨m, h49⟩ := «lemma:crossbar2» C E f A C A h46 h17 h47 h48
        have h50 : BE A m C := h49.1
        have h51 : RA E f m := h49.2
        have h52 : BE C m A := «axiom:betweennesssymmetry» A m C h50
        have h53 : BE C M P := «axiom:betweennesssymmetry» P M C h22
        have h54 : BE E M A := «axiom:betweennesssymmetry» A M E h23
        have h55 : EE M E A M := «lemma:congruencesymmetric» A M M E h25
        have h56 : EE E M A M := («lemma:congruenceflip» M E A M h55).2.1
        have h57 : EE M C P M := «lemma:congruencesymmetric» P M M C h24
        have h58 : EE M C M P := («lemma:congruenceflip» M C P M h57).2.2
        obtain ⟨F, h59⟩ := «postulate:Euclid5» C M P E A m h53 h54 h52 h56 h58 h29
        have h60 : BE E m F := h59.1
        have h61 : BE P A F := h59.2
        have h62 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h60))))
        have h63 : CO m E F := («lemma:collinearorder» E m F h62).1
        have h64 : CO E f m := «lemma:rayimpliescollinear» E f m h51
        have h65 : CO m E f := («lemma:collinearorder» E f m h64).2.2.1
        have h66 : NE E m := («lemma:betweennotequal» E m F h60).2.1
        have h67 : NE m E := «lemma:inequalitysymmetric» E m h66
        have h68 : CO E f F := «lemma:collinear4» m E f F h65 h63 h67
        have h69 : CO P A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h61))))
        have h70 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
        have h71 : NE P A := («lemma:betweennotequal» P A F h61).2.1
        have h72 : NE A P := «lemma:inequalitysymmetric» P A h71
        have h73 : CO A P F := («lemma:collinearorder» P A F h69).1
        have h74 : CO A P Q := («lemma:collinearorder» P A Q h70).1
        have h75 : CO P F Q := «lemma:collinear4» A P F Q h73 h74 h72
        have h76 : CO P Q F := («lemma:collinearorder» P F Q h75).2.2.2.1
        have h77 : NE E f := «lemma:ray2» E f m h51
        have h78 : NE P Q := («lemma:betweennotequal» P A Q h20).2.2
        have h79 : ME E f P Q := ⟨F, h77, h78, h68, h76⟩
        exact h45 h79
      have h81 : CO E C B := («lemma:collinearorder» B E C h9).2.1
      have h82 : NE B E := («lemma:betweennotequal» B E C h5).2.1
      have h83 : NE E B := «lemma:inequalitysymmetric» B E h82
      have h84 : SS A f E B := «lemma:samesidecollinear» A f E C B h30 h81 h83
      have h85 : SS f A E B := («lemma:samesidesymmetric» A f E B h84).1
      have h86 : BE C E B := «axiom:betweennesssymmetry» B E C h5
      have h87 : A = A := «cn:equalityreflexive» A
      have h88 : f = f := «cn:equalityreflexive» f
      obtain ⟨v1_X, v2_U, v3_V, h89'⟩ := id h85
      have h89 : NC E B f := h89'.2.2.2.2.1
      have h90 : NE E f := («lemma:NCdistinct» E B f h89).2.2.1
      have h91 : CO B E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      have h92 : CO E B C := («lemma:collinearorder» B E C h91).1
      have h93 : E = E := «cn:equalityreflexive» E
      have h94 : CO E B E := Or.inr (Or.inl h93)
      have h95 : NC E C f := «lemma:NChelper» E B f E C h89 h94 h92 h40
      have h96 : NC C E f := («lemma:NCorder» E C f h95).1
      have h152 : ¬(AO C E A C E f) := by
        intro h98
        have h99 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h87)) h43
        have h100 : RA E f f := «lemma:ray4» E f f (Or.inr (Or.inl h88)) h90
        have h101 : SU C E A A B := ⟨h99, h86⟩
        have h102 : SU C E f f B := ⟨h100, h86⟩
        have h103 : AO f E B A E B := «lemma:supplementinequality» C E f f B C E A A B h102 h101 h98
        have h104 : NC B E f := («lemma:NCorder» E B f h89).1
        have h105 : EA B E f f E B := «lemma:ABCequalsCBA» B E f h104
        have h106 : AO B E f A E B := «lemma:angleorderrespectscongruence2» f E B A E B B E f h103 h105
        have h107 : EA B E A A E B := «lemma:ABCequalsCBA» B E A h37
        have h108 : AO B E f B E A := «lemma:angleorderrespectscongruence» B E f A E B B E A h106 h107
        have h109 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl h33)) h83
        have h110 : RA E A A := «lemma:ray4» E A A (Or.inr (Or.inl h87)) h43
        obtain ⟨m, h111⟩ := «lemma:crossbar2» B E f A B A h108 h85 h109 h110
        have h112 : BE A m B := h111.1
        have h113 : RA E f m := h111.2
        have h114 : BE B m A := «axiom:betweennesssymmetry» A m B h112
        have h115 : BE B M Q := h19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h116 : BE E M A := «axiom:betweennesssymmetry» A M E h23
        have h117 : EE M E A M := «lemma:congruencesymmetric» A M M E h25
        have h118 : EE E M A M := («lemma:congruenceflip» M E A M h117).2.1
        have h119 : EE M B M Q := («lemma:congruenceflip» B M M Q h26).2.1
        have h120 : NC E A P := h29
        have h121 : NC P A E := («lemma:NCorder» E A P h120).2.2.2.2
        have h122 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
        have h123 : A = A := «cn:equalityreflexive» A
        have h124 : CO P A A := Or.inr (Or.inr (Or.inl h123))
        have h125 : NE A Q := («lemma:betweennotequal» P A Q h20).1
        have h126 : NE Q A := «lemma:inequalitysymmetric» A Q h125
        have h127 : NC Q A E := «lemma:NChelper» P A E Q A h121 h122 h124 h126
        have h128 : NC E A Q := («lemma:NCorder» Q A E h127).2.2.2.2
        obtain ⟨F, h129⟩ := «postulate:Euclid5» B M Q E A m h115 h116 h114 h118 h119 h128
        have h130 : BE E m F := h129.1
        have h131 : BE Q A F := h129.2
        have h132 : CO E m F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h130))))
        have h133 : CO m E F := («lemma:collinearorder» E m F h132).1
        have h134 : CO E f m := «lemma:rayimpliescollinear» E f m h113
        have h135 : CO m E f := («lemma:collinearorder» E f m h134).2.2.1
        have h136 : NE E m := («lemma:betweennotequal» E m F h130).2.1
        have h137 : NE m E := «lemma:inequalitysymmetric» E m h136
        have h138 : CO E f F := «lemma:collinear4» m E f F h135 h133 h137
        have h139 : CO Q A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h131))))
        have h140 : BE Q A P := «axiom:betweennesssymmetry» P A Q h20
        have h141 : CO Q A P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h140))))
        have h142 : NE Q A := («lemma:betweennotequal» Q A P h140).2.1
        have h143 : NE A Q := «lemma:inequalitysymmetric» Q A h142
        have h144 : CO A Q F := («lemma:collinearorder» Q A F h139).1
        have h145 : CO A Q P := («lemma:collinearorder» Q A P h141).1
        have h146 : CO Q F P := «lemma:collinear4» A Q F P h144 h145 h143
        have h147 : CO P Q F := («lemma:collinearorder» Q F P h146).2.2.1
        have h148 : NE E f := «lemma:ray2» E f m h113
        have h149 : NE Q P := («lemma:betweennotequal» Q A P h140).2.2
        have h150 : NE P Q := «lemma:inequalitysymmetric» Q P h149
        have h151 : ME E f P Q := ⟨F, h148, h150, h138, h147⟩
        exact h45 h151
      have h157 : EA C E A C E f := by
        have hf : (¬(EA C E A C E f)) → False := by
          intro h153
          have h154 : NC C E A := h42
          have h155 : NC C E f := h96
          have h156 : AO C E A C E f := «lemma:angletrichotomy2» C E A C E f h154 h155 h153 h80
          exact h152 h156
        exact Classical.byContradiction hf
      obtain ⟨d, a, p, q, h159⟩ := id h157
      have h160 : RA E A a := h159.2.1
      have h161 : RA E f q := h159.2.2.2.1
      have h162 : RA E C p := h159.2.2.1
      have h163 : RA E C d := h159.1
      have h164 : EE E d E p := h159.2.2.2.2.1
      have h165 : EE E a E q := h159.2.2.2.2.2.1
      have h166 : EE d a p q := h159.2.2.2.2.2.2.1
      have h167 : CO P Q A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h20)))))
      have h168 : d = p := «lemma:layoffunique» E C d p h163 h162 h164
      have h169 : EE d a d q := by subst h168; exact h166
      have h170 : EE a d q d := («lemma:congruenceflip» d a d q h169).1
      have h171 : EE a E q E := («lemma:congruenceflip» E a E q h165).1
      have h172 : NE E d := «lemma:raystrict» E C d h163
      have h173 : SS A f E C := h30
      have h174 : CO E C d := «lemma:rayimpliescollinear» E C d h163
      have h175 : SS A f E d := «lemma:samesidecollinear» A f E C d h173 h174 h172
      have h176 : CO E d E := Or.inr (Or.inl h93)
      have h177 : CO E E d := («lemma:collinearorder» E d E h176).2.2.1
      have h178 : SS A q E d := «lemma:sameside2» A f E d E q h175 h177 h161
      have h179 : SS q A E d := («lemma:samesidesymmetric» A q E d h178).1
      have h180 : SS q a E d := «lemma:sameside2» q A E d E a h179 h177 h160
      have h181 : SS a q E d := («lemma:samesidesymmetric» q a E d h180).1
      have h182 : a = q := «proposition:07» E d a q h172 h171 h170 h181
      have h183 : CO E A a := «lemma:rayimpliescollinear» E A a h160
      have h184 : CO E f q := «lemma:rayimpliescollinear» E f q h161
      have h185 : CO E A q := by subst h182; exact h183
      have h186 : CO q E A := («lemma:collinearorder» E A q h185).2.2.1
      have h187 : CO q E f := («lemma:collinearorder» E f q h184).2.2.1
      have h188 : NE E q := «lemma:raystrict» E f q h161
      have h189 : NE q E := «lemma:inequalitysymmetric» E q h188
      have h190 : CO E A f := «lemma:collinear4» q E A f h186 h187 h189
      have h191 : CO E f A := («lemma:collinearorder» E A f h190).2.2.2.1
      have h192 : NE P Q := («lemma:betweennotequal» P A Q h20).2.2
      have h193 : ME E f P Q := ⟨A, h90, h192, h191, h167⟩
      exact h45 h193
    exact Classical.byContradiction hf
  obtain ⟨F, h195⟩ := id h194
  have h196 : NE P Q := h195.2.1
  have h197 : PR P Q B C := h19.2.2.2.2.2.2.2.1
  have h198 : CO B C E := h11
  have h199 : NE C E := «lemma:inequalitysymmetric» E C h40
  have h200 : PR P Q E C := «lemma:collinearparallel» P Q B C E h197 h198 h40
  have h201 : PR E C P Q := «lemma:parallelsymmetric» P Q E C h200
  have h202 : CO P Q F := h195.2.2.2
  obtain ⟨G, h203⟩ := «lemma:triangletoparallelogram» E C P Q F h201 h202
  have h204 : PG F G C E := h203.1
  have h205 : PG G F E C := «lemma:PGflip» F G C E h204
  have h206 : PG F E C G := «lemma:PGrotate» G F E C h205
  have h207 : CO P Q F := h195.2.2.2
  have h208 : CO P Q G := h203.2
  have h209 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20))))
  have h210 : CO P Q A := («lemma:collinearorder» P A Q h209).2.2.2.1
  have h211 : PR F E C G := h206.1
  have h212 : NC F E G := («lemma:parallelNC» F E C G h211).2.2.2
  have h213 : NE F G := («lemma:NCdistinct» F E G h212).2.2.1
  have h214 : CO F G A := «lemma:collinear5» P Q F G A h196 h207 h208 h210
  have h215 : ET F E C A E C := «proposition:41» F E C G A h206 h214
  have h216 : PR P Q C B := («lemma:parallelflip» P Q B C h197).2.1
  have h217 : CO C B E := («lemma:collinearorder» B C E h198).1
  have h218 : NE E B := «lemma:inequalitysymmetric» B E h36
  have h219 : PR P Q E B := «lemma:collinearparallel» P Q C B E h216 h217 h218
  have h220 : PR P Q B E := («lemma:parallelflip» P Q E B h219).2.1
  have h221 : CO P Q A := h210
  have h222 : EE B E E C := («lemma:congruenceflip» E B E C h7).2.1
  have h223 : CO B E C := h9
  have h224 : E = E := «cn:equalityreflexive» E
  have h225 : CO B E E := Or.inr (Or.inr (Or.inl h224))
  have h226 : ET A B E A E C := «proposition:38» P Q B E A A E C h220 h221 h221 h222 h225 h223
  have h227 : ET A E C A B E := «axiom:ETsymmetric» A B E A E C h226
  have h228 : ET A E C A E B := («axiom:ETpermutation» A E C A B E h227).2.1
  have h229 : ET A E B A E C := «axiom:ETsymmetric» A E C A E B h228
  have h230 : E = E := «cn:equalityreflexive» E
  have h231 : CO A E E := Or.inr (Or.inr (Or.inl h230))
  have h232 : NC A E B := («lemma:NCorder» B E A h37).2.2.2.2
  have h233 : OS B A E C := ⟨E, h5, h231, h232⟩
  have h234 : PG F E C G := h206
  have h235 : PG E F G C := «lemma:PGflip» F E C G h234
  have h236 : TC F E C C G F := («proposition:34» E F G C h235).2.2.2.2
  have h237 : ET F E C C G F := «axiom:congruentequal» F E C C G F h236
  have h238 : ET F E C F C G := («axiom:ETpermutation» F E C C G F h237).2.2.2.2
  have h239 : ET F C G F E C := «axiom:ETsymmetric» F E C F C G h238
  have h240 : ET F C G F C E := («axiom:ETpermutation» F C G F E C h239).2.1
  have h241 : ET F C E F C G := «axiom:ETsymmetric» F C G F C E h240
  obtain ⟨m, h242⟩ := «lemma:diagonalsmeet» E F G C h235
  have h243 : BE E m G := h242.1
  have h244 : BE F m C := h242.2
  have h245 : CO F m C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h244))))
  have h246 : CO F C m := («lemma:collinearorder» F m C h245).2.2.2.1
  have h247 : PR F E C G := h234.1
  have h248 : NC F E C := («lemma:parallelNC» F E C G h247).1
  have h249 : NC F C E := («lemma:NCorder» F E C h248).2.2.2.1
  have h250 : OS E F C G := ⟨m, h243, h246, h249⟩
  have h251 : ET F C E F C G := h241
  have h252 : ET A E B A E C := h229
  have h253 : ET F E C A E C := h215
  have h254 : ET A E C F E C := «axiom:ETsymmetric» F E C A E C h253
  have h255 : ET A E B F E C := «axiom:ETtransitive» A E B A E C F E C h252 h254
  have h256 : ET A E B F C E := («axiom:ETpermutation» A E B F E C h255).2.1
  have h257 : ET A E C F E C := «axiom:ETsymmetric» F E C A E C h253
  have h258 : ET F C G F C E := «axiom:ETsymmetric» F C E F C G h251
  have h259 : ET F C G F E C := («axiom:ETpermutation» F C G F C E h258).2.1
  have h260 : ET F E C F C G := «axiom:ETsymmetric» F C G F E C h259
  have h261 : ET A E C F C G := «axiom:ETtransitive» A E C F E C F C G h257 h260
  have h262 : EF A B E C F E C G := «axiom:paste3» A E B F C E C G E m h256 h261 h5 (Or.inr (Or.inr (h230))) h243 (Or.inl h244)
  have h263 : RA E C c := h16.1
  have h264 : NC F E C := («lemma:parallelNC» F E C G h247).1
  have h265 : NC C E F := («lemma:NCorder» F C E h249).2.1
  have h266 : EA C E F C E F := «lemma:equalanglesreflexive» C E F h265
  have h267 : CO E f F := h195.2.2.1
  have h268 : SS f A E C := h16.2.2
  have h269 : (E = f) ∨ (E = F) ∨ (f = F) ∨ (BE f E F) ∨ (BE E f F) ∨ (BE E F f) := h267
  have h270 : NE F E := («lemma:NCdistinct» F E C h264).1
  have h271 : NE E F := «lemma:inequalitysymmetric» F E h270
  have h328 : RA E F f := by
    rcases h269 with h273 | h278 | h283 | h289 | h322 | h325
    · have h276 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h274
          have h275 : NE E f := h195.1
          exact h275 h273
        exact Classical.byContradiction hf
      exact h276
    · have h281 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h279
          have h280 : NE E F := h271
          exact h280 h278
        exact Classical.byContradiction hf
      exact h281
    · have h284 : F = F := «cn:equalityreflexive» F
      have h285 : NE E F := h271
      have h286 : RA E F F := «lemma:ray4» E F F (Or.inr (Or.inl h284)) h285
      have h287 : RA E F f := by subst h283; exact h286
      exact h287
    · have h320 : RA E F f := by
        have hf : (¬(RA E F f)) → False := by
          intro h290
          have h291 : E = E := «cn:equalityreflexive» E
          have h292 : CO E C E := Or.inr (Or.inl h291)
          have h293 : BE F E f := «axiom:betweennesssymmetry» f E F h289
          have h294 : NC E C F := («lemma:NCorder» C E F h265).1
          have h295 : OS F E C f := ⟨E, h293, h292, h294⟩
          have h296 : OS f E C F := «lemma:oppositesidesymmetric» F E C f h295
          have h297 : SS A f E C := («lemma:samesidesymmetric» f A E C h268).1
          have h298 : OS A E C F := «lemma:planeseparation» A f E C F h297 h296
          obtain ⟨j, h299⟩ := id h298
          have h300 : BE A j F := h299.1
          have h301 : CO E C j := h299.2.1
          have h302 : CO A j F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h300))))
          have h303 : CO P Q A := h210
          have h304 : CO P Q F := h195.2.2.2
          have h305 : NE P Q := («lemma:betweennotequal» P A Q h20).2.2
          have h306 : NE Q P := «lemma:inequalitysymmetric» P Q h305
          have h307 : CO Q A F := «lemma:collinear4» P Q A F h303 h304 h305
          have h308 : CO A F Q := («lemma:collinearorder» Q A F h307).2.1
          have h309 : CO Q P A := («lemma:collinearorder» P Q A h303).1
          have h310 : CO Q P F := («lemma:collinearorder» P Q F h304).1
          have h311 : CO P A F := «lemma:collinear4» Q P A F h309 h310 h306
          have h312 : CO A F P := («lemma:collinearorder» P A F h311).2.1
          have h313 : CO A F j := («lemma:collinearorder» A j F h302).2.2.2.1
          have h314 : NE P Q := («lemma:betweennotequal» P A Q h20).2.2
          have h315 : NE A F := («lemma:betweennotequal» A j F h300).2.2
          have h316 : CO P Q j := «lemma:collinear5» A F P Q j h315 h312 h308 h313
          have h317 : ME P Q E C := ⟨j, h314, h40, h316, h301⟩
          have h318 : PR P Q E C := h200
          obtain ⟨v4_U, v5_V, v6_u, v7_v, v8_X, h319'⟩ := id h318
          have h319 : ¬(ME P Q E C) := h319'.2.2.2.2.2.2.2.2.1
          exact h319 h317
        exact Classical.byContradiction hf
      exact h320
    · have h323 : RA E F f := «lemma:ray4» E f F (Or.inl h322) h271
      exact h323
    · have h326 : RA E F f := «lemma:ray4» E f F (Or.inr (Or.inr (h325))) h271
      exact h326
  have h329 : EA C E F c E f := «lemma:equalangleshelper» C E F C E F c f h266 h263 h328
  have h330 : EA F E C f E c := «lemma:equalanglesflip» C E F c E f h329
  have h331 : EA f E c J D K := h16.2.1
  have h332 : EA F E C J D K := «lemma:equalanglestransitive» F E C f E c J D K h330 h331
  have h333 : EA C E F F E C := «lemma:ABCequalsCBA» C E F h265
  have h334 : EA C E F J D K := «lemma:equalanglestransitive» C E F F E C J D K h333 h332
  have h335 : (PG F E C G) ∧ (EF A B E C F E C G) ∧ (EA C E F J D K) ∧ (CO F G A) := ⟨h206, h262, h334, h214⟩
  exact ⟨F, G, h335⟩

end Euclid
