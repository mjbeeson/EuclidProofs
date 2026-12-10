import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_III_02converse
import EuclidLean.L_III_29A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglebisectorunique
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_angletrichotomy
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_circleNC
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossbar
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_ray3
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_twosides
import EuclidLean.Prop09
import EuclidLean.Prop26B
import EuclidLean.PropIII_02
import EuclidLean.PropIII_21
import EuclidLean.PropIV_10
import EuclidLean.PropIV_2

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.11» (J O P Q A : 𝕄) (h1 : CI J O P Q) (h2 : ON A J) :
    ∃ B C D E, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E A) ∧ (EA E A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E A) ∧ (CR A C B D) := by
  have h3 : NE O A := «lemma:centernotoncircle» J O P Q A h1 h2
  obtain ⟨F, h4⟩ := «proposition:IV.10» O A h3
  have h5 : IS O A F := h4.1
  have h6 : DA O A F A O F := h4.2.1
  have h7 : DA O F A A O F := h4.2.2
  have h8 : (TR O A F) ∧ (EE O A O F) := h5
  have h9 : TR O A F := h8.1
  have h10 : NC O A F := h9
  obtain ⟨C, D, h11⟩ := «proposition:IV.2» J O P Q A O A F h1 h2 h10
  have h12 : ON C J := h11.1
  have h13 : ON D J := h11.2.1
  have h14 : EA A C D O A F := h11.2.2.1
  have h15 : EA A D C O F A := h11.2.2.2.1
  have h16 : EA C A D A O F := h11.2.2.2.2
  have h17 : EA A O F C A D := «lemma:equalanglessymmetric» C A D A O F h16
  have h18 : NC C A D := «lemma:equalanglesNC» A O F C A D h17
  have h19 : NC A C D := («lemma:NCorder» C A D h18).1
  have h20 : NC A D C := («lemma:NCorder» C A D h18).2.1
  have h21 : NC C D A := («lemma:NCorder» A C D h19).2.1
  have h22 : NC D C A := («lemma:NCorder» C D A h21).1
  have h23 : NC D A C := («lemma:NCorder» A D C h20).1
  have h24 : AS A O F A O F O F A := «lemma:doublesum2» O F A A O F h7
  have h25 : AS C A D C A D O F A := «lemma:anglesumrespectscongruence» A O F A O F O F A C A D C A D h24 h17 h17
  have h26 : EA O F A A D C := «lemma:equalanglessymmetric» A D C O F A h15
  have h27 : AS C A D C A D A D C := «lemma:angleaddition2» C A D C A D O F A A D C h25 h26
  have h28 : DA A D C C A D := «lemma:doublesum» C A D A D C h27
  have h29 : AS A O F A O F O A F := «lemma:doublesum2» O A F A O F h6
  have h30 : AS C A D C A D O A F := «lemma:anglesumrespectscongruence» A O F A O F O A F C A D C A D h29 h17 h17
  have h31 : EA O A F A C D := «lemma:equalanglessymmetric» A C D O A F h14
  have h32 : AS C A D C A D A C D := «lemma:angleaddition2» C A D C A D O A F A C D h30 h31
  have h33 : DA A C D C A D := «lemma:doublesum» C A D A C D h32
  obtain ⟨x, h34⟩ := «proposition:09» A D C h20
  have h35 : EA A D x x D C := h34.1
  have h36 : IA A D C x := h34.2
  obtain ⟨g, h, h37⟩ := id h36
  have h38 : RA D A g := h37.1
  have h39 : RA D C h := h37.2.1
  have h40 : BE g x h := h37.2.2
  have h41 : RA D g A := «lemma:ray5» D A g h38
  have h42 : RA D h C := «lemma:ray5» D C h h39
  have h43 : CO D A g := «lemma:rayimpliescollinear» D A g h38
  have h44 : CO D C h := «lemma:rayimpliescollinear» D C h h39
  have h45 : NE D g := «lemma:raystrict» D A g h38
  have h46 : NE D h := «lemma:raystrict» D C h h39
  have h47 : D = D := «cn:equalityreflexive» D
  have h48 : CO D A D := Or.inr (Or.inl h47)
  have h49 : CO D C D := Or.inr (Or.inl h47)
  have h50 : NC D A C := («lemma:NCorder» A D C h20).1
  have h51 : NC D g C := «lemma:NChelper» D A C D g h50 h48 h43 h45
  have h52 : NC D C g := («lemma:NCorder» D g C h51).2.2.2.1
  have h53 : NC D h g := «lemma:NChelper» D C g D h h52 h49 h44 h46
  have h54 : NC g D h := («lemma:NCorder» D h g h53).2.2.1
  have h55 : TR g D h := h54
  obtain ⟨y, h56⟩ := «lemma:crossbar» g D h x A C h55 h40 h41 h42
  have h57 : RA D x y := h56.1
  have h58 : BE A y C := h56.2
  have h59 : IC y J := «proposition:III.02» J O P Q A C y h1 h2 h12 h58
  have h60 : A = A := «cn:equalityreflexive» A
  have h61 : C = C := «cn:equalityreflexive» C
  have h62 : D = D := «cn:equalityreflexive» D
  have h63 : CO A C A := Or.inr (Or.inl h60)
  have h64 : CO A C C := Or.inr (Or.inr (Or.inl h61))
  have h65 : CO A y C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h58))))
  have h66 : CO A C y := («lemma:collinearorder» A y C h65).2.2.2.1
  have h67 : NE A y := («lemma:betweennotequal» A y C h58).2.1
  have h68 : NE y C := («lemma:betweennotequal» A y C h58).1
  have h69 : NC A y D := «lemma:NChelper» A C D A y h19 h63 h66 h67
  have h70 : NE y D := («lemma:NCdistinct» A y D h69).2.1
  have h71 : NE D y := «lemma:inequalitysymmetric» y D h70
  obtain ⟨k, B, h72⟩ := «postulate:line-circle» J O P Q y D h1 h59 h71
  have h73 : BE D y B := h72.2.1
  have h74 : ON B J := h72.2.2.2.1
  have h75 : (BE D y B) ∨ (B = y) ∨ (BE D B y) := Or.inl h73
  have h76 : RA D y B := «lemma:ray4» D B y (Or.inr (Or.inr (h73))) h71
  have h77 : RA D y x := «lemma:ray5» D x y h57
  have h78 : RA D x B := «lemma:ray3» D y x B h77 h76
  have h79 : B = B := «cn:equalityreflexive» B
  have h80 : NE D C := («lemma:NCdistinct» D C g h52).1
  have h81 : NE D A := («lemma:NCdistinct» D A C h50).1
  have h82 : (BE D C C) ∨ (C = C) ∨ (BE D C C) := Or.inr (Or.inl h61)
  have h83 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl h61)) h80
  have h84 : (BE D A A) ∨ (A = A) ∨ (BE D A A) := Or.inr (Or.inl h60)
  have h85 : RA D A A := «lemma:ray4» D A A (Or.inr (Or.inl h60)) h81
  have h86 : EA A D x B D C := «lemma:equalangleshelper» A D x x D C B C h35 h78 h83
  have h87 : EA B D C A D x := «lemma:equalanglessymmetric» A D x B D C h86
  have h88 : EA B D C A D B := «lemma:equalangleshelper» B D C A D x A B h87 h85 h78
  have h89 : EA A D B B D C := «lemma:equalanglessymmetric» B D C A D B h88
  have h90 : NC D y A := («lemma:NCorder» A y D h69).2.2.2.2
  have h91 : CO D y D := Or.inr (Or.inl h62)
  have h92 : CO D y B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h73))))
  have h93 : NE D B := («lemma:betweennotequal» D y B h73).2.2
  have h94 : NC D B A := «lemma:NChelper» D y A D B h90 h91 h92 h93
  have h95 : NC A D B := («lemma:NCorder» D B A h94).2.2.1
  have h96 : NC A B D := («lemma:NCorder» A D B h95).2.2.2.1
  have h97 : NC B D A := («lemma:NCorder» D B A h94).1
  have h98 : NE C y := «lemma:inequalitysymmetric» y C h68
  have h99 : NC C y D := «lemma:NChelper» A C D C y h19 h64 h66 h98
  have h100 : NC D y C := («lemma:NCorder» C y D h99).2.2.2.2
  have h101 : NC D B C := «lemma:NChelper» D y C D B h100 h91 h92 h93
  have h102 : EA A D B A D B := «lemma:equalanglesreflexive» A D B h95
  have h103 : RA D B y := «lemma:ray5» D y B h76
  have h104 : EA A D B A D y := «lemma:equalangleshelper» A D B A D B A y h102 h85 h103
  have h105 : NC B D C := («lemma:NCorder» D B C h101).1
  have h106 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h105
  have h107 : EA B D C y D C := «lemma:equalangleshelper» B D C B D C y C h106 h103 h83
  have h108 : AS A D B B D C A D C := ⟨y, h104, h107, h58⟩
  have h109 : DA A D C A D B := «lemma:sumofequalsisdouble» A D B B D C A D C h89 h108
  have h110 : EA A D B C A D := «lemma:anglebisectorunique» A D C A D B C A D h109 h28
  have h111 : EA B D C A D B := «lemma:equalanglessymmetric» A D B B D C h89
  have h112 : EA B D C C A D := «lemma:equalanglestransitive» B D C A D B C A D h111 h110
  obtain ⟨z, h113⟩ := «proposition:09» A C D h19
  have h114 : EA A C z z C D := h113.1
  have h115 : IA A C D z := h113.2
  obtain ⟨i, j, h116⟩ := id h115
  have h117 : RA C A i := h116.1
  have h118 : RA C D j := h116.2.1
  have h119 : BE i z j := h116.2.2
  have h120 : RA C i A := «lemma:ray5» C A i h117
  have h121 : RA C j D := «lemma:ray5» C D j h118
  have h122 : CO C A i := «lemma:rayimpliescollinear» C A i h117
  have h123 : CO C D j := «lemma:rayimpliescollinear» C D j h118
  have h124 : NE C i := «lemma:raystrict» C A i h117
  have h125 : NE C j := «lemma:raystrict» C D j h118
  have h126 : CO C A C := Or.inr (Or.inl h61)
  have h127 : CO C D C := Or.inr (Or.inl h61)
  have h128 : NC C A D := («lemma:NCorder» A C D h19).1
  have h129 : NC C i D := «lemma:NChelper» C A D C i h128 h126 h122 h124
  have h130 : NC C D i := («lemma:NCorder» C i D h129).2.2.2.1
  have h131 : NC C j i := «lemma:NChelper» C D i C j h130 h127 h123 h125
  have h132 : NC i C j := («lemma:NCorder» C j i h131).2.2.1
  have h133 : TR i C j := h132
  obtain ⟨w, h134⟩ := «lemma:crossbar» i C j z A D h133 h119 h120 h121
  have h135 : RA C z w := h134.1
  have h136 : BE A w D := h134.2
  have h137 : IC w J := «proposition:III.02» J O P Q A D w h1 h2 h13 h136
  have h138 : CO A D A := Or.inr (Or.inl h60)
  have h139 : CO A D D := Or.inr (Or.inr (Or.inl h62))
  have h140 : CO A w D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h136))))
  have h141 : CO A D w := («lemma:collinearorder» A w D h140).2.2.2.1
  have h142 : NE A w := («lemma:betweennotequal» A w D h136).2.1
  have h143 : NE w D := («lemma:betweennotequal» A w D h136).1
  have h144 : NC A w C := «lemma:NChelper» A D C A w h20 h138 h141 h142
  have h145 : NE w C := («lemma:NCdistinct» A w C h144).2.1
  have h146 : NE C w := «lemma:inequalitysymmetric» w C h145
  obtain ⟨l, E, h147⟩ := «postulate:line-circle» J O P Q w C h1 h137 h146
  have h148 : BE C w E := h147.2.1
  have h149 : ON E J := h147.2.2.2.1
  have h150 : (BE C w E) ∨ (E = w) ∨ (BE C E w) := Or.inl h148
  have h151 : RA C w E := «lemma:ray4» C E w (Or.inr (Or.inr (h148))) h146
  have h152 : RA C w z := «lemma:ray5» C z w h135
  have h153 : RA C z E := «lemma:ray3» C w z E h152 h151
  have h154 : NE C D := («lemma:NCdistinct» C D i h130).1
  have h155 : NE C A := («lemma:NCdistinct» C A D h128).1
  have h156 : (BE C D D) ∨ (D = D) ∨ (BE C D D) := Or.inr (Or.inl h47)
  have h157 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h62)) h154
  have h158 : (BE C A A) ∨ (A = A) ∨ (BE C A A) := Or.inr (Or.inl h60)
  have h159 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h60)) h155
  have h160 : EA A C z E C D := «lemma:equalangleshelper» A C z z C D E D h114 h153 h157
  have h161 : EA E C D A C z := «lemma:equalanglessymmetric» A C z E C D h160
  have h162 : EA E C D A C E := «lemma:equalangleshelper» E C D A C z A E h161 h159 h153
  have h163 : EA A C E E C D := «lemma:equalanglessymmetric» E C D A C E h162
  have h164 : NC C w A := («lemma:NCorder» A w C h144).2.2.2.2
  have h165 : CO C w C := Or.inr (Or.inl h61)
  have h166 : CO C w E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h148))))
  have h167 : NE C E := («lemma:betweennotequal» C w E h148).2.2
  have h168 : NC C E A := «lemma:NChelper» C w A C E h164 h165 h166 h167
  have h169 : NC A C E := («lemma:NCorder» C E A h168).2.2.1
  have h170 : NC A E C := («lemma:NCorder» A C E h169).2.2.2.1
  have h171 : NE D w := «lemma:inequalitysymmetric» w D h143
  have h172 : NC D w C := «lemma:NChelper» A D C D w h20 h139 h141 h171
  have h173 : NC C w D := («lemma:NCorder» D w C h172).2.2.2.2
  have h174 : NC C E D := «lemma:NChelper» C w D C E h173 h165 h166 h167
  have h175 : EA A C E A C E := «lemma:equalanglesreflexive» A C E h169
  have h176 : RA C E w := «lemma:ray5» C w E h151
  have h177 : EA A C E A C w := «lemma:equalangleshelper» A C E A C E A w h175 h159 h176
  have h178 : NC E C D := («lemma:NCorder» C E D h174).1
  have h179 : EA E C D E C D := «lemma:equalanglesreflexive» E C D h178
  have h180 : EA E C D w C D := «lemma:equalangleshelper» E C D E C D w D h179 h176 h157
  have h181 : AS A C E E C D A C D := ⟨w, h177, h180, h136⟩
  have h182 : DA A C D A C E := «lemma:sumofequalsisdouble» A C E E C D A C D h163 h181
  have h183 : EA A C E C A D := «lemma:anglebisectorunique» A C D A C E C A D h182 h33
  have h184 : EA E C D A C E := «lemma:equalanglessymmetric» A C E E C D h163
  have h185 : EA E C D C A D := «lemma:equalanglestransitive» E C D A C E C A D h184 h183
  have h186 : NE C y := «lemma:inequalitysymmetric» y C h68
  have h187 : NC C y D := «lemma:NChelper» A C D C y h19 h64 h66 h186
  have h188 : NC D y C := («lemma:NCorder» C y D h187).2.2.2.2
  have h189 : NC D B C := «lemma:NChelper» D y C D B h188 h91 h92 h93
  have h190 : NC B C D := («lemma:NCorder» D B C h189).2.1
  have h191 : NE D w := «lemma:inequalitysymmetric» w D h143
  have h192 : NC D w C := «lemma:NChelper» A D C D w h20 h139 h141 h191
  have h193 : NC C w D := («lemma:NCorder» D w C h192).2.2.2.2
  have h194 : NC C E D := «lemma:NChelper» C w D C E h193 h165 h166 h167
  have h195 : NC E D C := («lemma:NCorder» C E D h194).2.1
  have h196 : EE A B C D := «lemma:III.29A» J O P Q D A B A C D h1 h13 h2 h74 h2 h12 h13 h96 h21 h110
  have h197 : EE B C C D := «lemma:III.29A» J O P Q D B C A C D h1 h13 h74 h12 h2 h12 h13 h190 h21 h112
  have h198 : EE E D C D := «lemma:III.29A» J O P Q C E D A C D h1 h12 h149 h13 h2 h12 h13 h195 h21 h185
  have h199 : EE A E C D := «lemma:III.29A» J O P Q C A E A C D h1 h12 h2 h149 h2 h12 h13 h170 h21 h183
  have h200 : EE C D B C := «lemma:congruencesymmetric» B C C D h197
  have h201 : EE A B B C := «lemma:congruencetransitive» A B C D B C h196 h200
  have h202 : EE C D E D := «lemma:congruencesymmetric» E D C D h198
  have h203 : EE C D D E := («lemma:congruenceflip» C D E D h202).2.2
  have h204 : EE C D A E := «lemma:congruencesymmetric» A E C D h199
  have h205 : EE E D A E := «lemma:congruencetransitive» E D C D A E h198 h204
  have h206 : EE D E E A := («lemma:congruenceflip» E D A E h205).1
  have h207 : CO D B y := («lemma:collinearorder» D y B h92).2.2.2.1
  have h208 : CO D B B := Or.inr (Or.inr (Or.inl h79))
  have h209 : NE y B := («lemma:betweennotequal» D y B h73).1
  have h210 : NC y B A := «lemma:NChelper» D B A y B h94 h207 h208 h209
  have h211 : NC A B y := («lemma:NCorder» y B A h210).2.2.2.2
  have h212 : SS y y A B := «lemma:samesidereflexive» A B y h211
  have h213 : CO A A B := Or.inl h60
  have h214 : (BE A C y) ∨ (C = y) ∨ (BE A y C) := Or.inr (Or.inr (h58))
  have h215 : RA A y C := «lemma:ray4» A C y (Or.inr (Or.inr (h58))) h67
  have h216 : SS y C A B := «lemma:sameside2» y y A B A C h212 h213 h215
  have h217 : SS C y A B := («lemma:samesidesymmetric» y C A B h216).1
  have h218 : CO A B B := Or.inr (Or.inr (Or.inl h79))
  have h219 : BE B y D := «axiom:betweennesssymmetry» D y B h73
  have h220 : NE B y := «lemma:inequalitysymmetric» y B h209
  have h221 : (BE B D y) ∨ (D = y) ∨ (BE B y D) := Or.inr (Or.inr (h219))
  have h222 : RA B y D := «lemma:ray4» B D y (Or.inr (Or.inr (h219))) h220
  have h223 : SS C D A B := «lemma:sameside2» C y A B B D h217 h218 h222
  have h224 : NC y B C := «lemma:NChelper» D B C y B h189 h207 h208 h209
  have h225 : NC B C y := («lemma:NCorder» y B C h224).2.1
  have h226 : SS y y B C := «lemma:samesidereflexive» B C y h225
  have h227 : CO B C C := Or.inr (Or.inr (Or.inl h61))
  have h228 : BE C y A := «axiom:betweennesssymmetry» A y C h58
  have h229 : (BE C A y) ∨ (A = y) ∨ (BE C y A) := Or.inr (Or.inr (h228))
  have h230 : RA C y A := «lemma:ray4» C A y (Or.inr (Or.inr (h228))) h186
  have h231 : SS y A B C := «lemma:sameside2» y y B C C A h226 h227 h230
  have h232 : SS A y B C := («lemma:samesidesymmetric» y A B C h231).1
  have h233 : CO B B C := Or.inl h79
  have h234 : SS A D B C := «lemma:sameside2» A y B C B D h232 h233 h222
  have h235 : NC C D y := («lemma:NCorder» D y C h188).2.2.1
  have h236 : SS y y C D := «lemma:samesidereflexive» C D y h235
  have h237 : CO C C D := Or.inl h61
  have h238 : SS y A C D := «lemma:sameside2» y y C D C A h236 h237 h230
  have h239 : SS A y C D := («lemma:samesidesymmetric» y A C D h238).1
  have h240 : CO C D D := Or.inr (Or.inr (Or.inl h62))
  have h241 : NE y D := h70
  have h242 : (BE D B y) ∨ (B = y) ∨ (BE D y B) := Or.inr (Or.inr (h73))
  have h243 : RA D y B := h76
  have h244 : SS A B C D := «lemma:sameside2» A y C D D B h239 h240 h243
  have h245 : SS B A C D := («lemma:samesidesymmetric» A B C D h244).1
  have h246 : NC C D w := («lemma:NCorder» D w C h192).2.2.1
  have h247 : SS w w C D := «lemma:samesidereflexive» C D w h246
  have h248 : BE D w A := «axiom:betweennesssymmetry» A w D h136
  have h249 : NE w A := «lemma:inequalitysymmetric» A w h142
  have h250 : (BE D A w) ∨ (A = w) ∨ (BE D w A) := Or.inr (Or.inr (h248))
  have h251 : RA D w A := «lemma:ray4» D A w (Or.inr (Or.inr (h248))) h191
  have h252 : SS w A C D := «lemma:sameside2» w w C D D A h247 h240 h251
  have h253 : SS A w C D := («lemma:samesidesymmetric» w A C D h252).1
  have h254 : SS A E C D := «lemma:sameside2» A w C D C E h253 h237 h151
  have h255 : SS E A C D := («lemma:samesidesymmetric» A E C D h254).1
  have h256 : NC E C D := («lemma:NCorder» C E D h194).1
  have h257 : CO C w E := h166
  have h258 : CO E C w := («lemma:collinearorder» C w E h257).2.2.1
  have h259 : E = E := «cn:equalityreflexive» E
  have h260 : CO E C E := Or.inr (Or.inl h259)
  have h261 : NE w E := («lemma:betweennotequal» C w E h148).1
  have h262 : NC w E D := «lemma:NChelper» E C D w E h256 h258 h260 h261
  have h263 : NC E D w := («lemma:NCorder» w E D h262).2.1
  have h264 : SS w w E D := «lemma:samesidereflexive» E D w h263
  have h265 : CO E D D := Or.inr (Or.inr (Or.inl h62))
  have h266 : SS w A E D := «lemma:sameside2» w w E D D A h264 h265 h251
  have h267 : SS A w E D := («lemma:samesidesymmetric» w A E D h266).1
  have h268 : CO E E D := Or.inl h259
  have h269 : BE E w C := «axiom:betweennesssymmetry» C w E h148
  have h270 : NE E w := «lemma:inequalitysymmetric» w E h261
  have h271 : (BE E C w) ∨ (C = w) ∨ (BE E w C) := Or.inr (Or.inr (h269))
  have h272 : RA E w C := «lemma:ray4» E C w (Or.inr (Or.inr (h269))) h270
  have h273 : SS A C E D := «lemma:sameside2» A w E D E C h267 h268 h272
  have h274 : NC E C A := («lemma:NCorder» C E A h168).1
  have h275 : NC w E A := «lemma:NChelper» E C A w E h274 h258 h260 h261
  have h276 : NC E A w := («lemma:NCorder» w E A h275).2.1
  have h277 : SS w w E A := «lemma:samesidereflexive» E A w h276
  have h278 : CO E A A := Or.inr (Or.inr (Or.inl h60))
  have h279 : (BE A D w) ∨ (D = w) ∨ (BE A w D) := Or.inr (Or.inr (h136))
  have h280 : RA A w D := «lemma:ray4» A D w (Or.inr (Or.inr (h136))) h142
  have h281 : SS w D E A := «lemma:sameside2» w w E A A D h277 h278 h280
  have h282 : SS D w E A := («lemma:samesidesymmetric» w D E A h281).1
  have h283 : CO E E A := Or.inl h259
  have h284 : SS D C E A := «lemma:sameside2» D w E A E C h282 h283 h272
  have h285 : CI J O P Q := h1
  have h286 : EA B A C B D C := «proposition:III.21» J O P Q A B C D h285 h2 h74 h12 h13 h234
  have h287 : EA B A C C A D := «lemma:equalanglestransitive» B A C B D C C A D h286 h112
  have h288 : EA A C B A D B := «proposition:III.21» J O P Q C A B D h285 h12 h2 h74 h13 h223
  have h289 : EA A C B C A D := «lemma:equalanglestransitive» A C B A D B C A D h288 h110
  have h290 : EA C B D C A D := «proposition:III.21» J O P Q B C D A h285 h74 h12 h13 h2 h245
  have h291 : EA C E D C A D := «proposition:III.21» J O P Q E C D A h285 h149 h12 h13 h2 h255
  have h292 : EA E D A E C A := «proposition:III.21» J O P Q D E A C h285 h13 h149 h2 h12 h284
  have h293 : EA E C A A C E := «lemma:ABCequalsCBA» E C A h274
  have h294 : EA E D A A C E := «lemma:equalanglestransitive» E D A E C A A C E h292 h293
  have h295 : EA E D A C A D := «lemma:equalanglestransitive» E D A A C E C A D h294 h183
  have h296 : SS A C D E := «lemma:samesideflip» A C E D h273
  have h297 : EA D A E D C E := «proposition:III.21» J O P Q A D E C h285 h2 h13 h149 h12 h296
  have h298 : NC D C E := («lemma:NCorder» E D C h195).2.1
  have h299 : EA D C E E C D := «lemma:ABCequalsCBA» D C E h298
  have h300 : EA D A E E C D := «lemma:equalanglestransitive» D A E D C E E C D h297 h299
  have h301 : EA D A E C A D := «lemma:equalanglestransitive» D A E E C D C A D h300 h185
  have h302 : EA D C E C A D := «lemma:equalanglestransitive» D C E E C D C A D h299 h185
  have h303 : EE O A P Q := «axiom:circle-center-radius» J O P Q A h285 h2
  have h304 : EE O B P Q := «axiom:circle-center-radius» J O P Q B h285 h74
  have h305 : EE O E P Q := «axiom:circle-center-radius» J O P Q E h285 h149
  have h306 : EE O D P Q := «axiom:circle-center-radius» J O P Q D h285 h13
  have h307 : EE P Q O B := «lemma:congruencesymmetric» O B P Q h304
  have h308 : EE O A O B := «lemma:congruencetransitive» O A P Q O B h303 h307
  have h309 : EE P Q O E := «lemma:congruencesymmetric» O E P Q h305
  have h310 : EE O A O E := «lemma:congruencetransitive» O A P Q O E h303 h309
  have h311 : EE P Q O D := «lemma:congruencesymmetric» O D P Q h306
  have h312 : EE O A O D := «lemma:congruencetransitive» O A P Q O D h303 h311
  have h313 : NE A O := «lemma:inequalitysymmetric» O A h3
  have h314 : NE P Q := «axiom:nocollapse» O A P Q h3 h303
  have h315 : NC A y B := («lemma:NCorder» y B A h210).2.2.1
  have h316 : CO A y A := Or.inr (Or.inl h60)
  have h317 : NE A C := («lemma:NCdistinct» A C E h169).1
  have h318 : NC A C B := «lemma:NChelper» A y B A C h315 h316 h65 h317
  have h319 : NC A B C := («lemma:NCorder» A C B h318).2.2.2.1
  have h320 : NC B A C := («lemma:NCorder» A B C h319).1
  have h321 : OS B A C D := ⟨y, h219, h66, h318⟩
  have h322 : NC A C w := («lemma:NCorder» C w A h164).2.2.1
  have h323 : SS w w A C := «lemma:samesidereflexive» A C w h322
  have h324 : SS w E A C := «lemma:sameside2» w w A C C E h323 h64 h151
  have h325 : SS E w A C := («lemma:samesidesymmetric» w E A C h324).1
  have h326 : CO A A C := Or.inl h60
  have h327 : SS E D A C := «lemma:sameside2» E w A C A D h325 h326 h280
  have h332 : ¬(B = E) := by
    intro h328
    have h329 : E = B := «lemma:equalitysymmetric» B E h328
    have h330 : SS B D A C := by subst h328; exact h327
    have h331 : ¬(OS B A C D) := «lemma:samenotopposite» B D A C h330
    exact h331 h321
  have h333 : NE B E := h332
  have h334 : NE A B := («lemma:NCdistinct» A B C h319).1
  have h335 : NE A E := («lemma:NCdistinct» A E C h170).1
  have h336 : NC A B E := «lemma:circleNC» O A B E h308 h310 h313 h334 h335 h333
  have h337 : NE E C := («lemma:NCdistinct» E C A h274).1
  have h338 : (SS E C A B) ∨ (OS E A B C) := «lemma:twosides» A B E C h334 h337 h336 h319
  have h372 : SS E C A B := by
    rcases h338 with h340 | h343
    · have h341 : SS E C A B := h340
      exact h341
    · have h370 : SS E C A B := by
        have hf : (¬(SS E C A B)) → False := by
          intro h344
          have h345 : OS C A B E := «lemma:oppositesidesymmetric» E A B C h343
          obtain ⟨q, h346⟩ := id h345
          have h347 : BE C q E := h346.1
          have h348 : CO A B q := h346.2.1
          have h349 : IC q J := «proposition:III.02» J O P Q C E q h285 h12 h149 h347
          have h350 : BE A q B := «lemma:III.02converse» J O P Q A B q h285 h314 h2 h74 h334 h348 h349
          have h351 : NE A q := («lemma:betweennotequal» A q B h350).2.1
          have h352 : CO A B A := Or.inr (Or.inl h60)
          have h353 : NC A q C := «lemma:NChelper» A B C A q h319 h352 h348 h351
          have h354 : NC A C q := («lemma:NCorder» A q C h353).2.2.2.1
          have h355 : EA A C q A C q := «lemma:equalanglesreflexive» A C q h354
          have h356 : (BE C B B) ∨ (B = B) ∨ (BE C B B) := Or.inr (Or.inl h79)
          have h357 : NE C B := («lemma:NCdistinct» A C B h318).2.1
          have h358 : RA C B B := «lemma:ray4» C B B (Or.inr (Or.inl h79)) h357
          have h359 : AO A C q A C B := ⟨A, q, B, h350, h159, h358, h355⟩
          have h360 : (BE C q E) ∨ (q = E) ∨ (BE C E q) := Or.inl h347
          have h361 : RA C E q := «lemma:ray4» C q E (Or.inl h347) h167
          have h362 : EA A C E A C q := «lemma:equalangleshelper» A C E A C E A q h175 h159 h361
          have h363 : EA A C q A C E := «lemma:equalanglessymmetric» A C E A C q h362
          have h364 : EA A C q C A D := «lemma:equalanglestransitive» A C q A C E C A D h363 h183
          have h365 : EA C A D A C B := «lemma:equalanglessymmetric» A C B C A D h289
          have h366 : EA A C q A C B := «lemma:equalanglestransitive» A C q C A D A C B h364 h365
          have h367 : EA A C B A C q := «lemma:equalanglessymmetric» A C q A C B h366
          have h368 : AO A C B A C B := «lemma:angleorderrespectscongruence2» A C q A C B A C B h359 h367
          have h369 : ¬(AO A C B A C B) := «lemma:angletrichotomy» A C B A C B h368
          exact h369 h368
        exact Classical.byContradiction hf
      exact h370
  have h373 : EA A E B A C B := «proposition:III.21» J O P Q E A B C h285 h149 h2 h74 h12 h372
  have h374 : EA A E B C A D := «lemma:equalanglestransitive» A E B A C B C A D h373 h289
  have h375 : NE E D := («lemma:NCdistinct» E D w h263).1
  have h376 : NE A D := («lemma:NCdistinct» A D B h95).1
  have h377 : NC A E D := «lemma:circleNC» O A E D h310 h312 h313 h335 h376 h375
  have h378 : NC A E B := («lemma:NCorder» A B E h336).2.2.2.1
  have h379 : NE B D := «lemma:inequalitysymmetric» D B h93
  have h380 : (SS B D A E) ∨ (OS B A E D) := «lemma:twosides» A E B D h335 h379 h378 h377
  have h381 : SS D C A E := «lemma:samesideflip» D C E A h284
  have h382 : EA A D E A C E := «proposition:III.21» J O P Q D A E C h285 h13 h2 h149 h12 h381
  have h383 : EA A D E C A D := «lemma:equalanglestransitive» A D E A C E C A D h382 h183
  have h418 : SS B D A E := by
    rcases h380 with h385 | h388
    · have h386 : SS B D A E := h385
      exact h386
    · have h416 : SS B D A E := by
        have hf : (¬(SS B D A E)) → False := by
          intro h389
          have h390 : OS D A E B := «lemma:oppositesidesymmetric» B A E D h388
          obtain ⟨r, h391⟩ := id h390
          have h392 : BE D r B := h391.1
          have h393 : CO A E r := h391.2.1
          have h394 : IC r J := «proposition:III.02» J O P Q D B r h285 h13 h74 h392
          have h395 : BE A r E := «lemma:III.02converse» J O P Q A E r h285 h314 h2 h149 h335 h393 h394
          have h396 : NE A r := («lemma:betweennotequal» A r E h395).2.1
          have h397 : A = A := h60
          have h398 : CO A E A := Or.inr (Or.inl h397)
          have h399 : NC A r D := «lemma:NChelper» A E D A r h377 h398 h393 h396
          have h400 : NC A D r := («lemma:NCorder» A r D h399).2.2.2.1
          have h401 : EA A D r A D r := «lemma:equalanglesreflexive» A D r h400
          have h402 : (BE D E E) ∨ (E = E) ∨ (BE D E E) := Or.inr (Or.inl h259)
          have h403 : NE D E := («lemma:NCdistinct» D C E h298).2.2.1
          have h404 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl h259)) h403
          have h405 : AO A D r A D E := ⟨A, r, E, h395, h85, h404, h401⟩
          have h406 : (BE D r B) ∨ (r = B) ∨ (BE D B r) := Or.inl h392
          have h407 : RA D B r := «lemma:ray4» D r B (Or.inl h392) h93
          have h408 : EA A D B A D r := «lemma:equalangleshelper» A D B A D B A r h102 h85 h407
          have h409 : EA A D r A D B := «lemma:equalanglessymmetric» A D B A D r h408
          have h410 : EA A D r C A D := «lemma:equalanglestransitive» A D r A D B C A D h409 h110
          have h411 : EA C A D A D E := «lemma:equalanglessymmetric» A D E C A D h383
          have h412 : EA A D r A D E := «lemma:equalanglestransitive» A D r C A D A D E h410 h411
          have h413 : EA A D E A D r := «lemma:equalanglessymmetric» A D r A D E h412
          have h414 : AO A D E A D E := «lemma:angleorderrespectscongruence2» A D r A D E A D E h405 h413
          have h415 : ¬(AO A D E A D E) := «lemma:angletrichotomy» A D E A D E h414
          exact h415 h414
        exact Classical.byContradiction hf
      exact h416
  have h419 : EA A B E A D E := «proposition:III.21» J O P Q B A E D h285 h74 h2 h149 h13 h418
  have h420 : EA A B E C A D := «lemma:equalanglestransitive» A B E A D E C A D h419 h383
  have h421 : TR B A C := h320
  have h422 : NC C B D := («lemma:NCorder» B C D h190).1
  have h423 : TR C B D := h422
  have h424 : EA C A D C B D := «lemma:equalanglessymmetric» C B D C A D h290
  have h425 : EA B A C C B D := «lemma:equalanglestransitive» B A C C A D C B D h287 h424
  have h426 : EA C A D B D C := «lemma:equalanglessymmetric» B D C C A D h112
  have h427 : EA A C B B D C := «lemma:equalanglestransitive» A C B C A D B D C h289 h426
  have h428 : EE B A C B := («lemma:congruenceflip» A B B C h201).1
  have h429 : (EE A C B D) ∧ (EE B C C D) ∧ (EA A B C B C D) := «proposition:26B» B A C C B D h421 h423 h425 h427 h428
  have h430 : EA A B C B C D := h429.2.2
  have h431 : TR D C E := h298
  have h432 : EA C A D D C E := «lemma:equalanglessymmetric» D C E C A D h302
  have h433 : EA C B D D C E := «lemma:equalanglestransitive» C B D C A D D C E h290 h432
  have h434 : EA C A D C E D := «lemma:equalanglessymmetric» C E D C A D h291
  have h435 : EA B D C C E D := «lemma:equalanglestransitive» B D C C A D C E D h112 h434
  have h436 : EE C B D C := («lemma:congruenceflip» B C C D h197).1
  have h437 : (EE B D C E) ∧ (EE C D D E) ∧ (EA B C D C D E) := «proposition:26B» C B D D C E h423 h431 h433 h435 h436
  have h438 : EA B C D C D E := h437.2.2
  have h439 : NC E D A := («lemma:NCorder» A E D h377).2.1
  have h440 : TR E D A := h439
  have h441 : EA C A D E D A := «lemma:equalanglessymmetric» E D A C A D h295
  have h442 : EA D C E E D A := «lemma:equalanglestransitive» D C E C A D E D A h302 h441
  have h443 : EA C A D D A E := «lemma:equalanglessymmetric» D A E C A D h301
  have h444 : EA C E D D A E := «lemma:equalanglestransitive» C E D C A D D A E h291 h443
  have h445 : EE D C E D := («lemma:congruenceflip» C D D E h203).1
  have h446 : (EE C E D A) ∧ (EE D E E A) ∧ (EA C D E D E A) := «proposition:26B» D C E E D A h431 h440 h442 h444 h445
  have h447 : EA C D E D E A := h446.2.2
  have h448 : TR A E B := h378
  have h449 : EA C A D A E B := «lemma:equalanglessymmetric» A E B C A D h374
  have h450 : EA E D A A E B := «lemma:equalanglestransitive» E D A C A D A E B h295 h449
  have h451 : NC A B E := h336
  have h452 : EA A B E E B A := «lemma:ABCequalsCBA» A B E h451
  have h453 : EA E B A A B E := «lemma:equalanglessymmetric» A B E E B A h452
  have h454 : EA E B A C A D := «lemma:equalanglestransitive» E B A A B E C A D h453 h420
  have h455 : EA C A D E B A := «lemma:equalanglessymmetric» E B A C A D h454
  have h456 : EA D A E E B A := «lemma:equalanglestransitive» D A E C A D E B A h301 h455
  have h457 : EE E D A E := («lemma:congruenceflip» D E E A h206).1
  have h458 : (EE D A E B) ∧ (EE E A A B) ∧ (EA D E A E A B) := «proposition:26B» E D A A E B h440 h448 h450 h456 h457
  have h459 : EA D E A E A B := h458.2.2
  have h460 : EA E A B D E A := «lemma:equalanglessymmetric» D E A E A B h459
  have h461 : EA D E A C D E := «lemma:equalanglessymmetric» C D E D E A h447
  have h462 : EA C D E B C D := «lemma:equalanglessymmetric» B C D C D E h438
  have h463 : EA B C D A B C := «lemma:equalanglessymmetric» A B C B C D h430
  have h464 : EA E A B C D E := «lemma:equalanglestransitive» E A B D E A C D E h460 h461
  have h465 : EA E A B B C D := «lemma:equalanglestransitive» E A B C D E B C D h464 h462
  have h466 : EA E A B A B C := «lemma:equalanglestransitive» E A B B C D A B C h465 h463
  have h467 : BE B y D := «axiom:betweennesssymmetry» D y B h73
  have h468 : CR A C B D := ⟨y, h58, h467⟩
  have h469 : (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (ON E J) ∧ (EE A B B C) ∧ (EE B C C D) ∧ (EE C D D E) ∧ (EE D E E A) ∧ (EA E A B A B C) ∧ (EA A B C B C D) ∧ (EA B C D C D E) ∧ (EA C D E D E A) ∧ (CR A C B D) := ⟨h74, h12, h13, h149, h201, h197, h203, h206, h466, h430, h438, h447, h468⟩
  exact ⟨B, C, D, E, h469⟩

end Euclid
