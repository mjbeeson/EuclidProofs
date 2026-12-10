import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_III_16C
import EuclidLean.L_IV_3A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_angleorderrespectscongruence
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_anglesubtraction
import EuclidLean.L_anglesumcongruence
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinear5
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_crossbar2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_erectedperpendicularunique3
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_supplements
import EuclidLean.Prop05
import EuclidLean.Prop11
import EuclidLean.Prop16
import EuclidLean.Prop23B
import EuclidLean.Prop23C
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.3» (J K P Q B D E F : 𝕄) (h1 : CI J K P Q) (h2 : ON B J) (h3 : NC D E F) :
    ∃ A C L M N, (ON A J) ∧ (ON C J) ∧ (TA L M J A) ∧ (TA M N J B) ∧ (TA N L J C) ∧ (BE L A M) ∧ (BE M B N) ∧ (BE N C L) ∧ (EA L M N D E F) ∧ (EA L N M D F E) ∧ (EA M L N E D F) := by
  have h4 : NE K B := «lemma:centernotoncircle» J K P Q B h1 h2
  have h5 : EE K B P Q := «axiom:circle-center-radius» J K P Q B h1 h2
  have h6 : NE P Q := «axiom:nocollapse» K B P Q h4 h5
  have h7 : NE D E := («lemma:NCdistinct» D E F h3).1
  have h8 : NE E F := («lemma:NCdistinct» D E F h3).2.1
  have h9 : NE D F := («lemma:NCdistinct» D E F h3).2.2.1
  have h10 : NE F E := «lemma:inequalitysymmetric» E F h8
  obtain ⟨g, h11⟩ := «lemma:extension» F E F E h10 h10
  have h12 : BE F E g := h11.1
  obtain ⟨h, h13⟩ := «lemma:extension» E F E F h8 h8
  have h14 : BE E F h := h13.1
  have h15 : NC F E D := («lemma:NCorder» D E F h3).2.2.2.2
  have h16 : CO F E g := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
  have h17 : E = E := «cn:equalityreflexive» E
  have h18 : CO F E E := Or.inr (Or.inr (Or.inl h17))
  have h19 : NE E g := («lemma:betweennotequal» F E g h12).1
  have h20 : NC E g D := «lemma:NChelper» F E D E g h15 h18 h16 h19
  have h21 : NC D E g := («lemma:NCorder» E g D h20).2.2.1
  have h22 : NC E F D := («lemma:NCorder» F E D h15).1
  have h23 : CO E F h := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h24 : F = F := «cn:equalityreflexive» F
  have h25 : CO E F F := Or.inr (Or.inr (Or.inl h24))
  have h26 : NE F h := («lemma:betweennotequal» E F h h14).1
  have h27 : NC F h D := «lemma:NChelper» E F D F h h22 h25 h23 h26
  have h28 : NC D F h := («lemma:NCorder» F h D h27).2.2.1
  obtain ⟨o, h29⟩ := «lemma:extension» K B K B h4 h4
  have h30 : BE K B o := h29.1
  obtain ⟨r, h31⟩ := «proposition:11» K B o h30
  have h32 : NC K B r := «lemma:rightangleNC» K B r h31
  obtain ⟨a, y, h33⟩ := «proposition:23C» K B D E g r h4 h21 h32
  have h34 : RA K B y := h33.1
  have h35 : EA a K y D E g := h33.2.1
  have h36 : SS a r K B := h33.2.2
  have h37 : EA D E g a K y := «lemma:equalanglessymmetric» a K y D E g h35
  have h38 : NC a K y := «lemma:equalanglesNC» D E g a K y h37
  have h39 : NE K a := («lemma:NCdistinct» a K y h38).2.2.2.1
  have h40 : a = a := «cn:equalityreflexive» a
  have h41 : (BE K a a) ∨ (a = a) ∨ (BE K a a) := Or.inr (Or.inl h40)
  have h42 : RA K a a := «lemma:ray4» K a a (Or.inr (Or.inl h40)) h39
  have h43 : RA K y B := «lemma:ray5» K B y h34
  have h44 : EA D E g a K B := «lemma:equalangleshelper» D E g a K y a B h37 h42 h43
  obtain ⟨A, h45⟩ := «lemma:layoff» K a P Q h39 h6
  have h46 : RA K a A := h45.1
  have h47 : EE K A P Q := h45.2
  have h48 : ON A J := ⟨P, Q, K, h1, h47, h6⟩
  have h49 : B = B := «cn:equalityreflexive» B
  have h50 : (BE K B B) ∨ (B = B) ∨ (BE K B B) := Or.inr (Or.inl h49)
  have h51 : RA K B B := «lemma:ray4» K B B (Or.inr (Or.inl h49)) h4
  have h52 : EA D E g A K B := «lemma:equalangleshelper» D E g a K B A B h44 h46 h51
  have h53 : EA A K B D E g := «lemma:equalanglessymmetric» D E g A K B h52
  have h54 : NC A K B := «lemma:equalanglesNC» D E g A K B h52
  obtain ⟨c, z, h55⟩ := «proposition:23B» K B D F h r h4 h28 h32
  have h56 : RA K B z := h55.1
  have h57 : EA c K z D F h := h55.2.1
  have h58 : OS c K B r := h55.2.2
  have h59 : EA D F h c K z := «lemma:equalanglessymmetric» c K z D F h h57
  have h60 : NC c K z := «lemma:equalanglesNC» D F h c K z h59
  have h61 : NE K c := («lemma:NCdistinct» c K z h60).2.2.2.1
  have h62 : c = c := «cn:equalityreflexive» c
  have h63 : (BE K c c) ∨ (c = c) ∨ (BE K c c) := Or.inr (Or.inl h62)
  have h64 : RA K c c := «lemma:ray4» K c c (Or.inr (Or.inl h62)) h61
  have h65 : RA K z B := «lemma:ray5» K B z h56
  have h66 : EA D F h c K B := «lemma:equalangleshelper» D F h c K z c B h59 h64 h65
  obtain ⟨C, h67⟩ := «lemma:layoff» K c P Q h61 h6
  have h68 : RA K c C := h67.1
  have h69 : EE K C P Q := h67.2
  have h70 : ON C J := ⟨P, Q, K, h1, h69, h6⟩
  have h71 : EA D F h C K B := «lemma:equalangleshelper» D F h c K B C B h66 h68 h51
  have h72 : EA C K B D F h := «lemma:equalanglessymmetric» D F h C K B h71
  have h73 : NC C K B := «lemma:equalanglesNC» D F h C K B h71
  have h74 : K = K := «cn:equalityreflexive» K
  have h75 : CO K K B := Or.inl h74
  have h76 : SS r a K B := («lemma:samesidesymmetric» a r K B h36).1
  have h77 : SS r A K B := «lemma:sameside2» r a K B K A h76 h75 h46
  have h78 : SS A r K B := («lemma:samesidesymmetric» r A K B h77).1
  obtain ⟨e, h79⟩ := id h58
  have h80 : NC K B c := h79.2.2
  have h81 : SS c c K B := «lemma:samesidereflexive» K B c h80
  have h82 : SS c C K B := «lemma:sameside2» c c K B K C h81 h75 h68
  have h83 : SS C c K B := («lemma:samesidesymmetric» c C K B h82).1
  have h84 : OS C K B r := «lemma:planeseparation» C c K B r h83 h58
  have h85 : OS r K B C := «lemma:oppositesidesymmetric» C K B r h84
  have h86 : OS A K B C := «lemma:planeseparation» A r K B C h78 h85
  have h87 : NE A K := («lemma:NCdistinct» A K B h54).1
  obtain ⟨i, h88⟩ := «lemma:extension» A K A K h87 h87
  have h89 : BE A K i := h88.1
  have h90 : BE i K A := «axiom:betweennesssymmetry» A K i h89
  have h91 : NC D F E := («lemma:NCorder» F E D h15).2.2.1
  have h92 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h3
  have h93 : D = D := «cn:equalityreflexive» D
  have h94 : NE E D := «lemma:inequalitysymmetric» D E h7
  have h95 : (BE E D D) ∨ (D = D) ∨ (BE E D D) := Or.inr (Or.inl h93)
  have h96 : RA E D D := «lemma:ray4» E D D (Or.inr (Or.inl h93)) h94
  have h97 : BE g E F := «axiom:betweennesssymmetry» F E g h12
  have h98 : SU g E D D F := ⟨h96, h97⟩
  have h99 : SU A K B B i := ⟨h51, h89⟩
  have h100 : EA D E g g E D := «lemma:ABCequalsCBA» D E g h21
  have h101 : EA A K B g E D := «lemma:equalanglestransitive» A K B D E g g E D h53 h100
  have h102 : EA B K i D E F := «lemma:supplements» A K B g E D B i D F h101 h99 h98
  have h103 : TR D E F := h3
  have h104 : (AO E D F D F h) ∧ (AO F E D D F h) := «proposition:16» D E F h h103 h14
  have h105 : AO F E D D F h := h104.2
  have h106 : AO D E F D F h := «lemma:angleorderrespectscongruence2» F E D D F h D E F h105 h92
  have h107 : AO B K i D F h := «lemma:angleorderrespectscongruence2» D E F D F h B K i h106 h102
  have h108 : EA C K B B K C := «lemma:ABCequalsCBA» C K B h73
  have h109 : EA B K C C K B := «lemma:equalanglessymmetric» C K B B K C h108
  have h110 : EA B K C D F h := «lemma:equalanglestransitive» B K C C K B D F h h109 h72
  have h111 : AO B K i B K C := «lemma:angleorderrespectscongruence» B K i D F h B K C h107 h110
  have h112 : CO K B K := Or.inr (Or.inl h74)
  have h113 : NC K B A := («lemma:NCorder» A K B h54).2.1
  have h114 : OS A K B i := ⟨K, h89, h112, h113⟩
  have h115 : OS C K B A := «lemma:oppositesidesymmetric» A K B C h86
  obtain ⟨j, h116⟩ := id h115
  have h117 : BE C j A := h116.1
  have h118 : CO K B j := h116.2.1
  have h119 : NC K B C := h116.2.2
  have h120 : OS i K B A := «lemma:oppositesidesymmetric» A K B i h114
  obtain ⟨k, h121⟩ := id h120
  have h122 : NC K B i := h121.2.2
  have h123 : BE i k A := h121.1
  have h124 : CO K B k := h121.2.1
  have h125 : SS i C K B := ⟨A, k, j, h124, h118, h123, h117, h122, h119⟩
  have h126 : NE K C := («lemma:NCdistinct» K B C h119).2.2.1
  have h127 : C = C := «cn:equalityreflexive» C
  have h128 : (BE K C C) ∨ (C = C) ∨ (BE K C C) := Or.inr (Or.inl h127)
  have h129 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl h127)) h126
  obtain ⟨x, h130⟩ := «lemma:crossbar2» B K i C B C h111 h125 h51 h129
  have h131 : BE C x B := h130.1
  have h132 : RA K i x := h130.2
  have h133 : BE B x C := «axiom:betweennesssymmetry» C x B h131
  have h134 : CO A K i := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h89))))
  have h135 : CO K i x := «lemma:rayimpliescollinear» K i x h132
  have h136 : NE K i := («lemma:betweennotequal» A K i h89).1
  have h137 : CO K i A := («lemma:collinearorder» A K i h134).2.1
  have h138 : CO i K x := («lemma:collinearorder» K i x h135).1
  have h139 : CO i K A := («lemma:collinearorder» K i A h137).1
  have h140 : NE i K := «lemma:inequalitysymmetric» K i h136
  have h141 : CO K x A := «lemma:collinear4» i K x A h138 h139 h140
  have h142 : CO K A x := («lemma:collinearorder» K x A h141).2.2.2.1
  have h143 : NC K A B := («lemma:NCorder» A K B h54).1
  have h144 : OS B K A C := ⟨x, h133, h142, h143⟩
  have h145 : OS C K A B := «lemma:oppositesidesymmetric» B K A C h144
  obtain ⟨l, h146⟩ := id h145
  have h147 : NC K A C := h146.2.2
  have h148 : NE C K := («lemma:NCdistinct» C K B h73).1
  obtain ⟨n, h149⟩ := «lemma:extension» C K C K h148 h148
  have h150 : BE C K n := h149.1
  have h151 : BE n K C := «axiom:betweennesssymmetry» C K n h150
  have h152 : NC D E F := («lemma:NCorder» E F D h22).2.2.1
  have h153 : EA D F E E F D := «lemma:ABCequalsCBA» D F E h91
  have h154 : D = D := «cn:equalityreflexive» D
  have h155 : NE F D := «lemma:inequalitysymmetric» D F h9
  have h156 : (BE F D D) ∨ (D = D) ∨ (BE F D D) := Or.inr (Or.inl h93)
  have h157 : RA F D D := «lemma:ray4» F D D (Or.inr (Or.inl h154)) h155
  have h158 : BE h F E := «axiom:betweennesssymmetry» E F h h14
  have h159 : SU h F D D E := ⟨h157, h158⟩
  have h160 : SU C K B B n := ⟨h51, h150⟩
  have h161 : EA D F h h F D := «lemma:ABCequalsCBA» D F h h28
  have h162 : EA C K B h F D := «lemma:equalanglestransitive» C K B D F h h F D h72 h161
  have h163 : EA B K n D F E := «lemma:supplements» C K B h F D B n D E h162 h160 h159
  have h164 : TR D F E := h91
  have h165 : (AO F D E D E g) ∧ (AO E F D D E g) := «proposition:16» D F E g h164 h12
  have h166 : AO E F D D E g := h165.2
  have h167 : AO D F E D E g := «lemma:angleorderrespectscongruence2» E F D D E g D F E h166 h153
  have h168 : AO B K n D E g := «lemma:angleorderrespectscongruence2» D F E D E g B K n h167 h163
  have h169 : EA A K B B K A := «lemma:ABCequalsCBA» A K B h54
  have h170 : EA B K A A K B := «lemma:equalanglessymmetric» A K B B K A h169
  have h171 : EA B K A D E g := «lemma:equalanglestransitive» B K A A K B D E g h170 h53
  have h172 : AO B K n B K A := «lemma:angleorderrespectscongruence» B K n D E g B K A h168 h171
  have h173 : CO K B K := Or.inr (Or.inl h74)
  have h174 : NC K B C := («lemma:NCorder» C K B h73).2.1
  have h175 : OS C K B n := ⟨K, h150, h173, h174⟩
  have h176 : OS A K B C := «lemma:oppositesidesymmetric» C K B A h115
  obtain ⟨p, h177⟩ := id h176
  have h178 : BE A p C := h177.1
  have h179 : CO K B p := h177.2.1
  have h180 : NC K B A := h113
  have h181 : OS n K B C := «lemma:oppositesidesymmetric» C K B n h175
  obtain ⟨q, h182⟩ := id h181
  have h183 : NC K B n := h182.2.2
  have h184 : BE n q C := h182.1
  have h185 : CO K B q := h182.2.1
  have h186 : SS n A K B := ⟨C, q, p, h185, h179, h184, h178, h183, h180⟩
  have h187 : NE K A := («lemma:NCdistinct» K A C h147).1
  have h188 : A = A := «cn:equalityreflexive» A
  have h189 : (BE K A A) ∨ (A = A) ∨ (BE K A A) := Or.inr (Or.inl h188)
  have h190 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h188)) h187
  obtain ⟨t, h191⟩ := «lemma:crossbar2» B K n A B A h172 h186 h51 h190
  have h192 : BE A t B := h191.1
  have h193 : RA K n t := h191.2
  have h194 : BE B t A := «axiom:betweennesssymmetry» A t B h192
  have h195 : CO C K n := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h150))))
  have h196 : CO K n t := «lemma:rayimpliescollinear» K n t h193
  have h197 : NE K n := («lemma:betweennotequal» C K n h150).1
  have h198 : CO K n C := («lemma:collinearorder» C K n h195).2.1
  have h199 : CO n K t := («lemma:collinearorder» K n t h196).1
  have h200 : CO n K C := («lemma:collinearorder» K n C h198).1
  have h201 : NE n K := «lemma:inequalitysymmetric» K n h197
  have h202 : CO K t C := «lemma:collinear4» n K t C h199 h200 h201
  have h203 : CO K C t := («lemma:collinearorder» K t C h202).2.2.2.1
  have h204 : NC K C B := («lemma:NCorder» C K B h73).1
  have h205 : OS B K C A := ⟨t, h194, h203, h204⟩
  have h206 : OS A K C B := «lemma:oppositesidesymmetric» B K C A h205
  obtain ⟨f, h207⟩ := id h206
  have h208 : NC K C A := h207.2.2
  obtain ⟨M, u, h209⟩ := «lemma:IV.3A» J K P Q A B h1 h48 h2 h54
  have h210 : RR K A M := h209.1
  have h211 : RR K B M := h209.2.1
  have h212 : BE A u B := h209.2.2.1
  have h213 : BE K u M := h209.2.2.2.1
  have h214 : EA A M K B M K := h209.2.2.2.2.1
  have h215 : RR A u K := h209.2.2.2.2.2
  obtain ⟨N, v, h216⟩ := «lemma:IV.3A» J K P Q C B h1 h70 h2 h73
  have h217 : RR K C N := h216.1
  have h218 : RR K B N := h216.2.1
  have h219 : BE C v B := h216.2.2.1
  have h220 : BE K v N := h216.2.2.2.1
  have h221 : EA C N K B N K := h216.2.2.2.2.1
  have h222 : RR C v K := h216.2.2.2.2.2
  have h223 : NC C K A := («lemma:NCorder» K C A h208).1
  obtain ⟨L, w, h224⟩ := «lemma:IV.3A» J K P Q C A h1 h70 h48 h223
  have h225 : RR K C L := h224.1
  have h226 : RR K A L := h224.2.1
  have h227 : BE C w A := h224.2.2.1
  have h228 : BE K w L := h224.2.2.2.1
  have h229 : EA C L K A L K := h224.2.2.2.2.1
  have h230 : RR C w K := h224.2.2.2.2.2
  have h231 : CO A M L := «lemma:erectedperpendicularunique3» K A M L h210 h226
  have h232 : NE A B := («lemma:NCdistinct» K A B h143).2.1
  have h233 : NE B A := «lemma:inequalitysymmetric» A B h232
  have h234 : NE A C := («lemma:NCdistinct» K A C h147).2.1
  have h235 : NE C A := «lemma:inequalitysymmetric» A C h234
  have h236 : NE B C := («lemma:NCdistinct» K B C h174).2.1
  have h237 : NE C B := «lemma:inequalitysymmetric» B C h236
  have h238 : NE K u := («lemma:betweennotequal» K u M h213).2.1
  have h239 : NE K v := («lemma:betweennotequal» K v N h220).2.1
  have h240 : NE K w := («lemma:betweennotequal» K w L h228).2.1
  have h241 : A = A := «cn:equalityreflexive» A
  have h242 : CO K A A := Or.inr (Or.inr (Or.inl h241))
  have h243 : CO K K A := Or.inl h74
  have h244 : NC K A M := «lemma:rightangleNC» K A M h210
  have h245 : SS B B K A := «lemma:samesidereflexive» K A B h143
  have h246 : (BE A u B) ∨ (u = B) ∨ (BE A B u) := Or.inl h212
  have h247 : RA A B u := «lemma:ray4» A u B (Or.inl h212) h232
  have h248 : SS B u K A := «lemma:sameside2» B B K A A u h245 h242 h247
  have h249 : (BE K u M) ∨ (u = M) ∨ (BE K M u) := Or.inl h213
  have h250 : RA K u M := «lemma:ray4» K M u (Or.inr (Or.inr (h213))) h238
  have h251 : SS B M K A := «lemma:sameside2» B u K A K M h248 h243 h250
  have h252 : BE A w C := «axiom:betweennesssymmetry» C w A h227
  have h253 : (BE A w C) ∨ (w = C) ∨ (BE A C w) := Or.inl h252
  have h254 : RA A C w := «lemma:ray4» A w C (Or.inl h252) h234
  have h255 : SS C C K A := «lemma:samesidereflexive» K A C h147
  have h256 : SS C w K A := «lemma:sameside2» C C K A A w h255 h242 h254
  have h257 : (BE K w L) ∨ (w = L) ∨ (BE K L w) := Or.inl h228
  have h258 : RA K w L := «lemma:ray4» K L w (Or.inr (Or.inr (h228))) h240
  have h259 : SS C L K A := «lemma:sameside2» C w K A K L h256 h243 h258
  have h260 : SS M B K A := («lemma:samesidesymmetric» B M K A h251).1
  have h261 : OS M K A C := «lemma:planeseparation» M B K A C h260 h144
  have h262 : OS C K A M := «lemma:oppositesidesymmetric» M K A C h261
  have h263 : SS L C K A := («lemma:samesidesymmetric» C L K A h259).1
  have h264 : OS L K A M := «lemma:planeseparation» L C K A M h263 h262
  have h265 : OS M K A L := «lemma:oppositesidesymmetric» L K A M h264
  obtain ⟨s, h266⟩ := id h265
  have h267 : BE M s L := h266.1
  have h268 : CO K A s := h266.2.1
  have h269 : CO M s L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h267))))
  have h270 : CO M L s := («lemma:collinearorder» M s L h269).2.2.2.1
  have h271 : CO M L A := («lemma:collinearorder» A M L h231).2.1
  have h272 : NE M L := («lemma:betweennotequal» M s L h267).2.2
  have h273 : M = M := «cn:equalityreflexive» M
  have h274 : CO M L M := Or.inr (Or.inl h273)
  have h281 : s = A := by
    have hf : (NE s A) → False := by
      intro h275
      have h276 : CO s A M := «lemma:collinear5» M L s A M h272 h270 h271 h274
      have h277 : CO s A K := («lemma:collinearorder» K A s h268).2.2.2.2
      have h278 : CO A M K := «lemma:collinear4» s A M K h276 h277 h275
      have h279 : CO K A M := («lemma:collinearorder» A M K h278).2.2.1
      have h280 : NC K A M := h244
      exact nc_co_false h280 h279
    exact Classical.byContradiction hf
  have h282 : BE M A L := by subst h281; exact h267
  have h283 : CO B M N := «lemma:erectedperpendicularunique3» K B M N h211 h218
  have h284 : CO K B B := Or.inr (Or.inr (Or.inl h49))
  have h285 : NC K B M := «lemma:rightangleNC» K B M h211
  have h286 : SS A A K B := «lemma:samesidereflexive» K B A h180
  have h287 : BE B u A := «axiom:betweennesssymmetry» A u B h212
  have h288 : (BE B u A) ∨ (u = A) ∨ (BE B A u) := Or.inl h287
  have h289 : RA B A u := «lemma:ray4» B u A (Or.inl h287) h233
  have h290 : SS A u K B := «lemma:sameside2» A A K B B u h286 h284 h289
  have h291 : SS A M K B := «lemma:sameside2» A u K B K M h290 h75 h250
  have h292 : BE B v C := «axiom:betweennesssymmetry» C v B h219
  have h293 : (BE B v C) ∨ (v = C) ∨ (BE B C v) := Or.inl h292
  have h294 : RA B C v := «lemma:ray4» B v C (Or.inl h292) h236
  have h295 : SS C C K B := «lemma:samesidereflexive» K B C h174
  have h296 : SS C v K B := «lemma:sameside2» C C K B B v h295 h284 h294
  have h297 : (BE K v N) ∨ (v = N) ∨ (BE K N v) := Or.inl h220
  have h298 : RA K v N := «lemma:ray4» K N v (Or.inr (Or.inr (h220))) h239
  have h299 : SS C N K B := «lemma:sameside2» C v K B K N h296 h75 h298
  have h300 : SS M A K B := («lemma:samesidesymmetric» A M K B h291).1
  have h301 : OS M K B C := «lemma:planeseparation» M A K B C h300 h176
  have h302 : OS C K B M := «lemma:oppositesidesymmetric» M K B C h301
  have h303 : SS N C K B := («lemma:samesidesymmetric» C N K B h299).1
  have h304 : OS N K B M := «lemma:planeseparation» N C K B M h303 h302
  have h305 : OS M K B N := «lemma:oppositesidesymmetric» N K B M h304
  have h306 : CO M B N := («lemma:collinearorder» B M N h283).1
  obtain ⟨m, h307⟩ := id h305
  have h308 : BE M m N := h307.1
  have h309 : CO K B m := h307.2.1
  have h310 : CO M m N := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h308))))
  have h311 : CO M N m := («lemma:collinearorder» M m N h310).2.2.2.1
  have h312 : CO M N B := («lemma:collinearorder» B M N h283).2.1
  have h313 : NE M N := («lemma:betweennotequal» M m N h308).2.2
  have h314 : M = M := «cn:equalityreflexive» M
  have h315 : CO M N M := Or.inr (Or.inl h314)
  have h322 : m = B := by
    have hf : (NE m B) → False := by
      intro h316
      have h317 : CO m B M := «lemma:collinear5» M N m B M h313 h311 h312 h315
      have h318 : CO m B K := («lemma:collinearorder» K B m h309).2.2.2.2
      have h319 : CO B M K := «lemma:collinear4» m B M K h317 h318 h316
      have h320 : CO K B M := («lemma:collinearorder» B M K h319).2.2.1
      have h321 : NC K B M := h285
      exact nc_co_false h321 h320
    exact Classical.byContradiction hf
  have h323 : BE M B N := by subst h322; exact h308
  have h324 : CO C N L := «lemma:erectedperpendicularunique3» K C N L h217 h225
  have h325 : C = C := «cn:equalityreflexive» C
  have h326 : CO K C C := Or.inr (Or.inr (Or.inl h325))
  have h327 : CO K K C := Or.inl h74
  have h328 : NC K C N := «lemma:rightangleNC» K C N h217
  have h329 : NC K C B := («lemma:NCorder» C K B h73).1
  have h330 : SS B B K C := «lemma:samesidereflexive» K C B h329
  have h331 : (BE C v B) ∨ (v = B) ∨ (BE C B v) := Or.inl h219
  have h332 : RA C B v := «lemma:ray4» C v B (Or.inl h219) h237
  have h333 : SS B v K C := «lemma:sameside2» B B K C C v h330 h326 h332
  have h334 : SS B N K C := «lemma:sameside2» B v K C K N h333 h327 h298
  have h335 : (BE C w A) ∨ (w = A) ∨ (BE C A w) := Or.inl h227
  have h336 : RA C A w := «lemma:ray4» C w A (Or.inl h227) h235
  have h337 : SS A A K C := «lemma:samesidereflexive» K C A h208
  have h338 : SS A w K C := «lemma:sameside2» A A K C C w h337 h326 h336
  have h339 : SS A L K C := «lemma:sameside2» A w K C K L h338 h327 h258
  have h340 : SS N B K C := («lemma:samesidesymmetric» B N K C h334).1
  have h341 : OS N K C A := «lemma:planeseparation» N B K C A h340 h205
  have h342 : OS A K C N := «lemma:oppositesidesymmetric» N K C A h341
  have h343 : SS L A K C := («lemma:samesidesymmetric» A L K C h339).1
  have h344 : OS L K C N := «lemma:planeseparation» L A K C N h343 h342
  have h345 : OS N K C L := «lemma:oppositesidesymmetric» L K C N h344
  have h346 : CO N C L := («lemma:collinearorder» C N L h324).1
  obtain ⟨G, h347⟩ := id h345
  have h348 : BE N G L := h347.1
  have h349 : CO K C G := h347.2.1
  have h350 : CO N G L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h348))))
  have h351 : CO N L G := («lemma:collinearorder» N G L h350).2.2.2.1
  have h352 : CO N L C := («lemma:collinearorder» C N L h324).2.1
  have h353 : NE N L := («lemma:betweennotequal» N G L h348).2.2
  have h354 : N = N := «cn:equalityreflexive» N
  have h355 : CO N L N := Or.inr (Or.inl h354)
  have h362 : G = C := by
    have hf : (NE G C) → False := by
      intro h356
      have h357 : CO G C N := «lemma:collinear5» N L G C N h353 h351 h352 h355
      have h358 : CO G C K := («lemma:collinearorder» K C G h349).2.2.2.2
      have h359 : CO C N K := «lemma:collinear4» G C N K h357 h358 h356
      have h360 : CO K C N := («lemma:collinearorder» C N K h359).2.2.1
      have h361 : NC K C N := h328
      exact nc_co_false h361 h360
    exact Classical.byContradiction hf
  have h363 : BE N C L := by subst h362; exact h348
  have h364 : RR L A K := «lemma:8.2» K A L h226
  have h365 : BE L A M := «axiom:betweennesssymmetry» M A L h282
  have h366 : TA L M J A := «lemma:III.16C» J K P Q A L M h1 h48 h365 h364
  have h367 : RR M B K := «lemma:8.2» K B M h211
  have h368 : TA M N J B := «lemma:III.16C» J K P Q B M N h1 h2 h323 h367
  have h369 : RR N C K := «lemma:8.2» K C N h217
  have h370 : TA N L J C := «lemma:III.16C» J K P Q C N L h1 h70 h363 h369
  have h371 : NC A u K := «lemma:rightangleNC» A u K h215
  have h372 : NE M K := («lemma:NCdistinct» K B M h285).2.2.2.2.2
  have h373 : NE K A := «lemma:inequalitysymmetric» A K h87
  have h374 : NC K A u := («lemma:NCorder» A u K h371).2.2.1
  have h375 : TR K A u := h374
  have h376 : AS u K A K A u K u B := «proposition:32» K A u B h375 h212
  have h377 : NC K M A := («lemma:NCorder» K A M h244).2.2.2.1
  have h378 : TR K M A := h377
  have h379 : AS A K M K M A K A L := «proposition:32» K M A L h378 h282
  have h380 : CO A u B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h212))))
  have h381 : NE u B := («lemma:betweennotequal» A u B h212).1
  have h382 : NE B u := «lemma:inequalitysymmetric» u B h381
  have h383 : RR B u K := «lemma:collinearright» A u K B h215 h380 h382
  have h384 : RR K u B := «lemma:8.2» B u K h383
  have h385 : EA K u B K A L := «lemma:Euclid4» K u B K A L h384 h226
  have h386 : NC M K A := («lemma:NCorder» K M A h377).1
  have h387 : EA M K A M K A := «lemma:equalanglesreflexive» M K A h386
  have h388 : RA K M u := «lemma:ray5» K u M h250
  have h389 : RA K A A := «lemma:ray4» K A A (Or.inr (Or.inl h241)) h373
  have h390 : EA M K A u K A := «lemma:equalangleshelper» M K A M K A u A h387 h388 h389
  have h391 : EA u K A M K A := «lemma:equalanglessymmetric» M K A u K A h390
  have h392 : EA M K A A K M := «lemma:ABCequalsCBA» M K A h386
  have h393 : EA u K A A K M := «lemma:equalanglestransitive» u K A M K A A K M h391 h392
  have h394 : EA K A u K A u := «lemma:equalanglesreflexive» K A u h374
  have h395 : AS A K M K A u K u B := «lemma:anglesumrespectscongruence» u K A K A u K u B A K M K A u h376 h393 h394
  have h396 : AS A K M K A u K A L := «lemma:anglesumcongruence» A K M K A u K u B K A L h395 h385
  have h397 : EA K M A K A u := «lemma:anglesubtraction» A K M K M A K A L K A u h379 h396
  have h398 : BE M u K := «axiom:betweennesssymmetry» K u M h213
  have h399 : (BE M u K) ∨ (u = K) ∨ (BE M K u) := Or.inl h398
  have h400 : RA M K u := «lemma:ray4» M u K (Or.inl h398) h372
  have h401 : NC A M K := («lemma:NCorder» K A M h244).2.1
  have h402 : EA A M K A M K := «lemma:equalanglesreflexive» A M K h401
  have h403 : NE M A := («lemma:NCdistinct» K M A h377).2.1
  have h404 : (BE M A A) ∨ (A = A) ∨ (BE M A A) := Or.inr (Or.inl h188)
  have h405 : RA M A A := «lemma:ray4» M A A (Or.inr (Or.inl h241)) h403
  have h406 : EA A M K A M u := «lemma:equalangleshelper» A M K A M K A u h402 h405 h400
  have h407 : NC K B M := «lemma:rightangleNC» K B M h211
  have h408 : NC K M B := («lemma:NCorder» K B M h407).2.2.2.1
  have h409 : EA K M B K M B := «lemma:equalanglesreflexive» K M B h408
  have h410 : NE M B := («lemma:NCdistinct» K M B h408).2.1
  have h411 : (BE M B B) ∨ (B = B) ∨ (BE M B B) := Or.inr (Or.inl h49)
  have h412 : RA M B B := «lemma:ray4» M B B (Or.inr (Or.inl h49)) h410
  have h413 : EA K M B u M B := «lemma:equalangleshelper» K M B K M B u B h409 h400 h412
  have h414 : AS A M K K M B A M B := ⟨u, h406, h413, h212⟩
  have h415 : EA B M K A M K := «lemma:equalanglessymmetric» A M K B M K h214
  have h416 : EA K M B B M K := «lemma:ABCequalsCBA» K M B h408
  have h417 : EA K M B A M K := «lemma:equalanglestransitive» K M B B M K A M K h416 h415
  have h418 : AS A M K A M K A M B := «lemma:anglesumrespectscongruence» A M K K M B A M B A M K A M K h414 h402 h417
  have h419 : NC B A K := («lemma:NCorder» K B A h180).2.1
  have h420 : TR B A K := h419
  have h421 : AS K B A B A K B K i := «proposition:32» B A K i h420 h89
  have h422 : TR K A B := h143
  have h423 : EE K A K B := «lemma:radiiequal» J K P Q A B h1 h48 h2
  have h424 : IS K A B := ⟨h422, h423⟩
  have h425 : EA K A B K B A := «proposition:05» K A B h424
  have h426 : EA K B A K A B := «lemma:equalanglessymmetric» K A B K B A h425
  have h427 : EA B A K K A B := «lemma:ABCequalsCBA» B A K h419
  have h428 : AS K A B K A B B K i := «lemma:anglesumrespectscongruence» K B A B A K B K i K A B K A B h421 h426 h427
  have h429 : (BE A K K) ∨ (K = K) ∨ (BE A K K) := Or.inr (Or.inl h74)
  have h430 : RA A K K := «lemma:ray4» A K K (Or.inr (Or.inl h74)) h87
  have h431 : RA A u B := «lemma:ray5» A B u h247
  have h432 : EA K A u K A B := «lemma:equalangleshelper» K A u K A u K B h394 h430 h431
  have h433 : EA A M K K M A := «lemma:ABCequalsCBA» A M K h401
  have h434 : EA A M K K A u := «lemma:equalanglestransitive» A M K K M A K A u h433 h397
  have h435 : EA A M K K A B := «lemma:equalanglestransitive» A M K K A u K A B h434 h432
  have h436 : EA K A B A M K := «lemma:equalanglessymmetric» A M K K A B h435
  have h437 : EA B K i A M B := «lemma:angleaddition» K A B K A B B K i A M K A M K A M B h428 h436 h436 h418
  have h438 : EA A M B B K i := «lemma:equalanglessymmetric» B K i A M B h437
  have h439 : EA A M B D E F := «lemma:equalanglestransitive» A M B B K i D E F h438 h102
  have h440 : (BE M L A) ∨ (L = A) ∨ (BE M A L) := Or.inr (Or.inr (h282))
  have h441 : RA M A L := «lemma:ray4» M L A (Or.inr (Or.inr (h282))) h403
  have h442 : BE N B M := «axiom:betweennesssymmetry» M B N h323
  have h443 : (BE M N B) ∨ (N = B) ∨ (BE M B N) := Or.inr (Or.inr (h323))
  have h444 : RA M B N := «lemma:ray4» M N B (Or.inr (Or.inr (h323))) h410
  have h445 : NC A M B := «lemma:equalanglesNC» B K i A M B h437
  have h446 : EA A M B A M B := «lemma:equalanglesreflexive» A M B h445
  have h447 : EA A M B L M N := «lemma:equalangleshelper» A M B A M B L N h446 h441 h444
  have h448 : EA L M N A M B := «lemma:equalanglessymmetric» A M B L M N h447
  have h449 : EA L M N D E F := «lemma:equalanglestransitive» L M N A M B D E F h448 h439
  have h450 : NC C v K := «lemma:rightangleNC» C v K h222
  have h451 : NE N K := («lemma:NCdistinct» K C N h328).2.2.2.2.2
  have h452 : NE K C := «lemma:inequalitysymmetric» C K h148
  have h453 : NC K C v := («lemma:NCorder» C v K h450).2.2.1
  have h454 : TR K C v := h453
  have h455 : AS v K C K C v K v B := «proposition:32» K C v B h454 h219
  have h456 : NC K N C := («lemma:NCorder» K C N h328).2.2.2.1
  have h457 : TR K N C := h456
  have h458 : AS C K N K N C K C L := «proposition:32» K N C L h457 h363
  have h459 : CO C v B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h219))))
  have h460 : NE v B := («lemma:betweennotequal» C v B h219).1
  have h461 : NE B v := «lemma:inequalitysymmetric» v B h460
  have h462 : RR B v K := «lemma:collinearright» C v K B h222 h459 h461
  have h463 : RR K v B := «lemma:8.2» B v K h462
  have h464 : EA K v B K C L := «lemma:Euclid4» K v B K C L h463 h225
  have h465 : NC N K C := («lemma:NCorder» K N C h456).1
  have h466 : EA N K C N K C := «lemma:equalanglesreflexive» N K C h465
  have h467 : RA K N v := «lemma:ray5» K v N h298
  have h468 : RA K C C := «lemma:ray4» K C C (Or.inr (Or.inl h325)) h452
  have h469 : EA N K C v K C := «lemma:equalangleshelper» N K C N K C v C h466 h467 h468
  have h470 : EA v K C N K C := «lemma:equalanglessymmetric» N K C v K C h469
  have h471 : EA N K C C K N := «lemma:ABCequalsCBA» N K C h465
  have h472 : EA v K C C K N := «lemma:equalanglestransitive» v K C N K C C K N h470 h471
  have h473 : EA K C v K C v := «lemma:equalanglesreflexive» K C v h453
  have h474 : AS C K N K C v K v B := «lemma:anglesumrespectscongruence» v K C K C v K v B C K N K C v h455 h472 h473
  have h475 : AS C K N K C v K C L := «lemma:anglesumcongruence» C K N K C v K v B K C L h474 h464
  have h476 : EA K N C K C v := «lemma:anglesubtraction» C K N K N C K C L K C v h458 h475
  have h477 : BE N v K := «axiom:betweennesssymmetry» K v N h220
  have h478 : (BE N v K) ∨ (v = K) ∨ (BE N K v) := Or.inl h477
  have h479 : RA N K v := «lemma:ray4» N v K (Or.inl h477) h451
  have h480 : NC C N K := («lemma:NCorder» K C N h328).2.1
  have h481 : EA C N K C N K := «lemma:equalanglesreflexive» C N K h480
  have h482 : NE N C := («lemma:NCdistinct» K N C h456).2.1
  have h483 : (BE N C C) ∨ (C = C) ∨ (BE N C C) := Or.inr (Or.inl h127)
  have h484 : RA N C C := «lemma:ray4» N C C (Or.inr (Or.inl h325)) h482
  have h485 : EA C N K C N v := «lemma:equalangleshelper» C N K C N K C v h481 h484 h479
  have h486 : NC K B N := «lemma:rightangleNC» K B N h218
  have h487 : NC K N B := («lemma:NCorder» K B N h486).2.2.2.1
  have h488 : EA K N B K N B := «lemma:equalanglesreflexive» K N B h487
  have h489 : NE N B := («lemma:NCdistinct» K N B h487).2.1
  have h490 : (BE N B B) ∨ (B = B) ∨ (BE N B B) := Or.inr (Or.inl h49)
  have h491 : RA N B B := «lemma:ray4» N B B (Or.inr (Or.inl h49)) h489
  have h492 : EA K N B v N B := «lemma:equalangleshelper» K N B K N B v B h488 h479 h491
  have h493 : AS C N K K N B C N B := ⟨v, h485, h492, h219⟩
  have h494 : EA B N K C N K := «lemma:equalanglessymmetric» C N K B N K h221
  have h495 : EA K N B B N K := «lemma:ABCequalsCBA» K N B h487
  have h496 : EA K N B C N K := «lemma:equalanglestransitive» K N B B N K C N K h495 h494
  have h497 : AS C N K C N K C N B := «lemma:anglesumrespectscongruence» C N K K N B C N B C N K C N K h493 h481 h496
  have h498 : NC B C K := («lemma:NCorder» K B C h174).2.1
  have h499 : TR B C K := h498
  have h500 : AS K B C B C K B K n := «proposition:32» B C K n h499 h150
  have h501 : TR K C B := h329
  have h502 : EE K C K B := «lemma:radiiequal» J K P Q C B h1 h70 h2
  have h503 : IS K C B := ⟨h501, h502⟩
  have h504 : EA K C B K B C := «proposition:05» K C B h503
  have h505 : EA K B C K C B := «lemma:equalanglessymmetric» K C B K B C h504
  have h506 : EA B C K K C B := «lemma:ABCequalsCBA» B C K h498
  have h507 : AS K C B K C B B K n := «lemma:anglesumrespectscongruence» K B C B C K B K n K C B K C B h500 h505 h506
  have h508 : (BE C K K) ∨ (K = K) ∨ (BE C K K) := Or.inr (Or.inl h74)
  have h509 : RA C K K := «lemma:ray4» C K K (Or.inr (Or.inl h74)) h148
  have h510 : RA C v B := «lemma:ray5» C B v h332
  have h511 : EA K C v K C B := «lemma:equalangleshelper» K C v K C v K B h473 h509 h510
  have h512 : EA C N K K N C := «lemma:ABCequalsCBA» C N K h480
  have h513 : EA C N K K C v := «lemma:equalanglestransitive» C N K K N C K C v h512 h476
  have h514 : EA C N K K C B := «lemma:equalanglestransitive» C N K K C v K C B h513 h511
  have h515 : EA K C B C N K := «lemma:equalanglessymmetric» C N K K C B h514
  have h516 : EA B K n C N B := «lemma:angleaddition» K C B K C B B K n C N K C N K C N B h507 h515 h515 h497
  have h517 : EA C N B B K n := «lemma:equalanglessymmetric» B K n C N B h516
  have h518 : EA C N B D F E := «lemma:equalanglestransitive» C N B B K n D F E h517 h163
  have h519 : (BE N L C) ∨ (L = C) ∨ (BE N C L) := Or.inr (Or.inr (h363))
  have h520 : RA N C L := «lemma:ray4» N L C (Or.inr (Or.inr (h363))) h482
  have h521 : BE M B N := «axiom:betweennesssymmetry» N B M h442
  have h522 : (BE N M B) ∨ (M = B) ∨ (BE N B M) := Or.inr (Or.inr (h442))
  have h523 : RA N B M := «lemma:ray4» N M B (Or.inr (Or.inr (h442))) h489
  have h524 : NC C N B := «lemma:equalanglesNC» B K n C N B h516
  have h525 : EA C N B C N B := «lemma:equalanglesreflexive» C N B h524
  have h526 : EA C N B L N M := «lemma:equalangleshelper» C N B C N B L M h525 h520 h523
  have h527 : EA L N M C N B := «lemma:equalanglessymmetric» C N B L N M h526
  have h528 : EA L N M D F E := «lemma:equalanglestransitive» L N M C N B D F E h527 h518
  have h529 : EA D E F L M N := «lemma:equalanglessymmetric» L M N D E F h449
  have h530 : NC L M N := «lemma:equalanglesNC» D E F L M N h529
  have h531 : NC N M L := («lemma:NCorder» L M N h530).2.2.2.2
  have h532 : TR N M L := h531
  obtain ⟨b, h533⟩ := «lemma:extension» M L M L h272 h272
  have h534 : BE M L b := h533.1
  have h535 : AS L N M N M L N L b := «proposition:32» N M L b h532 h534
  obtain ⟨d, h536⟩ := «lemma:extension» E D E D h94 h94
  have h537 : BE E D d := h536.1
  have h538 : NC F E D := h15
  have h539 : TR F E D := h538
  have h540 : AS D F E F E D F D d := «proposition:32» F E D d h539 h537
  have h541 : EA D F E L N M := «lemma:equalanglessymmetric» L N M D F E h528
  have h542 : EA F E D D E F := «lemma:ABCequalsCBA» F E D h538
  have h543 : EA L M N N M L := «lemma:ABCequalsCBA» L M N h530
  have h544 : EA D E F N M L := «lemma:equalanglestransitive» D E F L M N N M L h529 h543
  have h545 : EA F E D N M L := «lemma:equalanglestransitive» F E D D E F N M L h542 h544
  have h546 : EA F D d N L b := «lemma:angleaddition» D F E F E D F D d L N M N M L N L b h540 h541 h545 h535
  have h547 : CO E D d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h537))))
  have h548 : CO E D D := Or.inr (Or.inr (Or.inl h154))
  have h549 : NE D d := («lemma:betweennotequal» E D d h537).1
  have h550 : NE d D := «lemma:inequalitysymmetric» D d h549
  have h551 : NC E D F := («lemma:NCorder» D E F h152).1
  have h552 : NC d D F := «lemma:NChelper» E D F d D h551 h547 h548 h550
  have h553 : EA d D F F D d := «lemma:ABCequalsCBA» d D F h552
  have h554 : EA d D F N L b := «lemma:equalanglestransitive» d D F F D d N L b h553 h546
  have h555 : CO M L b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h534))))
  have h556 : L = L := «cn:equalityreflexive» L
  have h557 : CO M L L := Or.inr (Or.inr (Or.inl h556))
  have h558 : NE L b := («lemma:betweennotequal» M L b h534).1
  have h559 : NE b L := «lemma:inequalitysymmetric» L b h558
  have h560 : NC M L N := («lemma:NCorder» L M N h530).1
  have h561 : NC b L N := «lemma:NChelper» M L N b L h560 h555 h557 h559
  have h562 : NC N L b := («lemma:NCorder» b L N h561).2.2.2.2
  have h563 : EA N L b b L N := «lemma:ABCequalsCBA» N L b h562
  have h564 : EA d D F b L N := «lemma:equalanglestransitive» d D F N L b b L N h554 h563
  have h565 : (BE D F F) ∨ (F = F) ∨ (BE D F F) := Or.inr (Or.inl h24)
  have h566 : RA D F F := «lemma:ray4» D F F (Or.inr (Or.inl h24)) h9
  have h567 : BE d D E := «axiom:betweennesssymmetry» E D d h537
  have h568 : SU d D F F E := ⟨h566, h567⟩
  have h569 : NE L N := («lemma:NCdistinct» b L N h561).2.1
  have h570 : N = N := «cn:equalityreflexive» N
  have h571 : (BE L N N) ∨ (N = N) ∨ (BE L N N) := Or.inr (Or.inl h354)
  have h572 : RA L N N := «lemma:ray4» L N N (Or.inr (Or.inl h570)) h569
  have h573 : BE b L M := «axiom:betweennesssymmetry» M L b h534
  have h574 : SU b L N N M := ⟨h572, h573⟩
  have h575 : EA F D E N L M := «lemma:supplements» d D F b L N F E N M h564 h568 h574
  have h576 : EA N L M F D E := «lemma:equalanglessymmetric» F D E N L M h575
  have h577 : NC N L M := («lemma:NCorder» L M N h530).2.2.1
  have h578 : EA M L N N L M := «lemma:ABCequalsCBA» M L N h560
  have h579 : EA M L N F D E := «lemma:equalanglestransitive» M L N N L M F D E h578 h576
  have h580 : NC F D E := («lemma:NCorder» D F E h91).1
  have h581 : EA F D E E D F := «lemma:ABCequalsCBA» F D E h580
  have h582 : EA M L N E D F := «lemma:equalanglestransitive» M L N F D E E D F h579 h581
  have h583 : (ON A J) ∧ (ON C J) ∧ (TA L M J A) ∧ (TA M N J B) ∧ (TA N L J C) ∧ (BE L A M) ∧ (BE M B N) ∧ (BE N C L) ∧ (EA L M N D E F) ∧ (EA L N M D F E) ∧ (EA M L N E D F) := ⟨h48, h70, h366, h368, h370, h365, h323, h363, h449, h528, h582⟩
  exact ⟨A, C, L, M, N, h583⟩

end Euclid
