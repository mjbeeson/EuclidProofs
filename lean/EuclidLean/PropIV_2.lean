import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_III_16C
import EuclidLean.L_IV_2A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_RTcongruence
import EuclidLean.L_RTsymmetric
import EuclidLean.L_angleaddition
import EuclidLean.L_angleorderrespectscongruence2
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_crossbar2
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_fivehelper
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_sameside2
import EuclidLean.L_samesidecollinear
import EuclidLean.L_samesideflip
import EuclidLean.L_samesidereflexive
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_samesidetransitive
import EuclidLean.L_supplements
import EuclidLean.Prop10
import EuclidLean.Prop11
import EuclidLean.Prop13
import EuclidLean.Prop23C
import EuclidLean.Prop32
import EuclidLean.PropIII_02
import EuclidLean.PropIII_32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.2» (J G P Q A D E F : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : NC D E F) :
    ∃ X Y, (ON X J) ∧ (ON Y J) ∧ (EA A X Y D E F) ∧ (EA A Y X D F E) ∧ (EA X A Y E D F) := by
  have h4 : NE G A := «lemma:centernotoncircle» J G P Q A h1 h2
  have h5 : EE G A P Q := «axiom:circle-center-radius» J G P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» G A P Q h4 h5
  obtain ⟨a, h7⟩ := «lemma:extension» G A G A h4 h4
  have h8 : BE G A a := h7.1
  obtain ⟨h, h9⟩ := «proposition:11» G A a h8
  have h10 : NC G A h := «lemma:rightangleNC» G A h h9
  have h11 : NE A h := («lemma:NCdistinct» G A h h10).2.1
  have h12 : NE h A := «lemma:inequalitysymmetric» A h h11
  obtain ⟨g, h13⟩ := «lemma:extension» h A h A h12 h12
  have h14 : BE h A g := h13.1
  have h15 : BE g A h := «axiom:betweennesssymmetry» h A g h14
  have h16 : RR h A G := «lemma:8.2» G A h h9
  have h17 : CO h A g := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h18 : NE A g := («lemma:betweennotequal» h A g h14).1
  have h19 : NE g A := «lemma:inequalitysymmetric» A g h18
  have h20 : RR g A G := «lemma:collinearright» h A G g h16 h17 h19
  have h21 : TA h g J A := «lemma:III.16C» J G P Q A h g h1 h2 h14 h16
  have h22 : TA g h J A := «lemma:III.16C» J G P Q A g h h1 h2 h15 h20
  have h23 : NC h A G := («lemma:NCorder» G A h h10).2.2.2.2
  have h24 : h = h := «cn:equalityreflexive» h
  have h25 : CO h A h := Or.inr (Or.inl h24)
  have h26 : NE h g := («lemma:betweennotequal» h A g h14).2.2
  have h27 : NC h g G := «lemma:NChelper» h A G h g h23 h25 h17 h26
  have h28 : NC g h G := («lemma:NCorder» h g G h27).1
  have h29 : NC A h G := («lemma:NCorder» h A G h23).1
  have h30 : NC g A G := «lemma:rightangleNC» g A G h20
  have h31 : NC A g G := («lemma:NCorder» g A G h30).1
  have h32 : CO A h g := («lemma:collinearorder» h A g h17).1
  have h33 : CO A g h := («lemma:collinearorder» h A g h17).2.1
  obtain ⟨c, k, h34⟩ := «proposition:23C» A h D E F G h11 h3 h29
  have h35 : RA A h k := h34.1
  have h36 : EA c A k D E F := h34.2.1
  have h37 : SS c G A h := h34.2.2
  have h38 : EA D E F c A k := «lemma:equalanglessymmetric» c A k D E F h36
  have h39 : NC c A k := «lemma:equalanglesNC» D E F c A k h38
  have h40 : NE A c := («lemma:NCdistinct» c A k h39).2.2.2.1
  have h41 : c = c := «cn:equalityreflexive» c
  have h42 : (BE A c c) ∨ (c = c) ∨ (BE A c c) := Or.inr (Or.inl h41)
  have h43 : RA A c c := «lemma:ray4» A c c (Or.inr (Or.inl h41)) h40
  have h44 : RA A k h := «lemma:ray5» A h k h35
  have h45 : EA D E F c A h := «lemma:equalangleshelper» D E F c A k c h h38 h43 h44
  have h46 : SS c G h A := «lemma:samesideflip» c G A h h37
  have h47 : SS c G h g := «lemma:samesidecollinear» c G h A g h46 h17 h26
  obtain ⟨Y, h48⟩ := «lemma:IV.2A» J G P Q h g A c h1 h21 h47
  have h49 : ON Y J := h48.1
  have h50 : RA A c Y := h48.2
  have h51 : NC D F E := («lemma:NCorder» D E F h3).2.2.2.1
  obtain ⟨b, l, h52⟩ := «proposition:23C» A g D F E G h18 h51 h31
  have h53 : RA A g l := h52.1
  have h54 : EA b A l D F E := h52.2.1
  have h55 : SS b G A g := h52.2.2
  have h56 : EA D F E b A l := «lemma:equalanglessymmetric» b A l D F E h54
  have h57 : NC b A l := «lemma:equalanglesNC» D F E b A l h56
  have h58 : NE A b := («lemma:NCdistinct» b A l h57).2.2.2.1
  have h59 : b = b := «cn:equalityreflexive» b
  have h60 : (BE A b b) ∨ (b = b) ∨ (BE A b b) := Or.inr (Or.inl h59)
  have h61 : RA A b b := «lemma:ray4» A b b (Or.inr (Or.inl h59)) h58
  have h62 : RA A l g := «lemma:ray5» A g l h53
  have h63 : EA D F E b A g := «lemma:equalangleshelper» D F E b A l b g h56 h61 h62
  have h64 : SS b G g A := «lemma:samesideflip» b G A g h55
  have h65 : CO g A h := («lemma:collinearorder» A g h h33).1
  have h66 : NE g h := «lemma:inequalitysymmetric» h g h26
  have h67 : SS b G g h := «lemma:samesidecollinear» b G g A h h64 h65 h66
  obtain ⟨X, h68⟩ := «lemma:IV.2A» J G P Q g h A b h1 h22 h67
  have h69 : ON X J := h68.1
  have h70 : RA A b X := h68.2
  have h71 : SS b G h g := «lemma:samesideflip» b G g h h67
  have h72 : SS G b h g := («lemma:samesidesymmetric» b G h g h71).1
  have h73 : SS c b h g := «lemma:samesidetransitive» c G h g b h47 h72
  have h74 : h = h := «cn:equalityreflexive» h
  have h75 : (BE A h h) ∨ (h = h) ∨ (BE A h h) := Or.inr (Or.inl h24)
  have h76 : RA A h h := «lemma:ray4» A h h (Or.inr (Or.inl h74)) h11
  have h77 : SS G c h g := («lemma:samesidesymmetric» c G h g h47).1
  have h78 : SS G Y h g := «lemma:sameside2» G c h g A Y h77 h17 h50
  have h79 : SS Y G h g := («lemma:samesidesymmetric» G Y h g h78).1
  have h80 : g = g := «cn:equalityreflexive» g
  have h81 : (BE A g g) ∨ (g = g) ∨ (BE A g g) := Or.inr (Or.inl h80)
  have h82 : RA A g g := «lemma:ray4» A g g (Or.inr (Or.inl h80)) h18
  have h83 : SS G b g h := («lemma:samesidesymmetric» b G g h h67).1
  have h84 : SS G X g h := «lemma:sameside2» G b g h A X h83 h65 h70
  have h85 : SS G X h g := «lemma:samesideflip» G X g h h84
  have h86 : SS X G h g := («lemma:samesidesymmetric» G X h g h85).1
  have h87 : SS X Y h g := «lemma:samesidetransitive» X G h g Y h86 h78
  have h88 : SS Y X h g := («lemma:samesidesymmetric» X Y h g h87).1
  have h89 : SS Y X g h := «lemma:samesideflip» Y X h g h88
  have h90 : EA D E F Y A h := «lemma:equalangleshelper» D E F c A h Y h h45 h50 h76
  have h91 : NC Y A h := «lemma:equalanglesNC» D E F Y A h h90
  have h92 : EA Y A h h A Y := «lemma:ABCequalsCBA» Y A h h91
  have h93 : EA h A Y Y A h := «lemma:equalanglessymmetric» Y A h h A Y h92
  have h94 : EA Y A h D E F := «lemma:equalanglessymmetric» D E F Y A h h90
  have h95 : EA h A Y D E F := «lemma:equalanglestransitive» h A Y Y A h D E F h93 h94
  have h96 : EA D E F h A Y := «lemma:equalanglessymmetric» h A Y D E F h95
  have h97 : EA D F E X A g := «lemma:equalangleshelper» D F E b A g X g h63 h70 h82
  have h98 : NC X A g := «lemma:equalanglesNC» D F E X A g h97
  have h99 : EA X A g g A X := «lemma:ABCequalsCBA» X A g h98
  have h100 : EA g A X X A g := «lemma:equalanglessymmetric» X A g g A X h99
  have h101 : EA X A g D F E := «lemma:equalanglessymmetric» D F E X A g h97
  have h102 : EA g A X D F E := «lemma:equalanglestransitive» g A X X A g D F E h100 h101
  have h103 : EA D F E g A X := «lemma:equalanglessymmetric» g A X D F E h102
  obtain ⟨u, s, t, h104⟩ := id h88
  have h105 : NC h g Y := h104.2.2.2.2.1
  have h106 : CO h g A := («lemma:collinearorder» A h g h32).2.1
  have h107 : g = g := «cn:equalityreflexive» g
  have h108 : CO h g g := Or.inr (Or.inr (Or.inl h107))
  have h109 : NC A g Y := «lemma:NChelper» h g Y A g h105 h106 h108 h18
  have h110 : NC Y A g := («lemma:NCorder» A g Y h109).2.2.1
  have h111 : RT g A Y Y A h := «proposition:13» h A g Y h14 h110
  have h112 : RT Y A h g A Y := «lemma:RTsymmetric» g A Y Y A h h111
  have h113 : RT D E F g A Y := «lemma:RTcongruence» Y A h g A Y D E F h112 h94
  have h114 : NE F D := («lemma:NCdistinct» D F E h51).2.2.2.1
  obtain ⟨q, h115⟩ := «lemma:extension» F D F D h114 h114
  have h116 : BE F D q := h115.1
  have h117 : NC E F D := («lemma:NCorder» D E F h3).2.1
  have h118 : TR E F D := h117
  have h119 : AS D E F E F D E D q := «proposition:32» E F D q h118 h116
  have h120 : AO E F D g A Y := «lemma:fivehelper» D E F E F D E D q g A Y h119 h113
  have h121 : NC D F E := («lemma:NCorder» D E F h3).2.2.2.1
  have h122 : EA D F E E F D := «lemma:ABCequalsCBA» D F E h121
  have h123 : AO D F E g A Y := «lemma:angleorderrespectscongruence2» E F D g A Y D F E h120 h122
  have h124 : AO g A X g A Y := «lemma:angleorderrespectscongruence2» D F E g A Y g A X h123 h102
  have h125 : SS X Y g h := «lemma:samesideflip» X Y h g h87
  have h126 : CO g h A := («lemma:collinearorder» h g A h106).1
  have h127 : SS X Y g A := «lemma:samesidecollinear» X Y g h A h125 h126 h19
  have h128 : SS X Y A g := «lemma:samesideflip» X Y g A h127
  have h129 : (BE A g g) ∨ (g = g) ∨ (BE A g g) := h81
  have h130 : RA A g g := «lemma:ray4» A g g (Or.inr (Or.inl h107)) h18
  have h131 : Y = Y := «cn:equalityreflexive» Y
  have h132 : NE A Y := («lemma:NCdistinct» A g Y h109).2.2.1
  have h133 : (BE A Y Y) ∨ (Y = Y) ∨ (BE A Y Y) := Or.inr (Or.inl h131)
  have h134 : RA A Y Y := «lemma:ray4» A Y Y (Or.inr (Or.inl h131)) h132
  obtain ⟨w, h135⟩ := «lemma:crossbar2» g A X Y g Y h124 h128 h130 h134
  have h136 : BE Y w g := h135.1
  have h137 : RA A X w := h135.2
  have h138 : NC A Y g := («lemma:NCorder» Y A g h110).1
  have h139 : SS g g A Y := «lemma:samesidereflexive» A Y g h138
  have h140 : CO A Y Y := Or.inr (Or.inr (Or.inl h131))
  have h141 : NE Y g := («lemma:NCdistinct» A Y g h138).2.1
  have h142 : (BE Y w g) ∨ (w = g) ∨ (BE Y g w) := Or.inl h136
  have h143 : RA Y g w := «lemma:ray4» Y w g (Or.inl h136) h141
  have h144 : SS g w A Y := «lemma:sameside2» g g A Y Y w h139 h140 h143
  obtain ⟨z, x, y, h145⟩ := id h144
  have h146 : NC A Y w := h145.2.2.2.2.2
  have h147 : SS w w A Y := «lemma:samesidereflexive» A Y w h146
  have h148 : A = A := «cn:equalityreflexive» A
  have h149 : CO A A Y := Or.inl h148
  have h150 : RA A w X := «lemma:ray5» A X w h137
  have h151 : SS w X A Y := «lemma:sameside2» w w A Y A X h147 h149 h150
  have h152 : SS X w A Y := («lemma:samesidesymmetric» w X A Y h151).1
  have h153 : SS w g A Y := («lemma:samesidesymmetric» g w A Y h144).1
  have h154 : SS X g A Y := «lemma:samesidetransitive» X w A Y g h152 h153
  have h155 : CO A Y A := Or.inr (Or.inl h148)
  have h156 : OS g A Y h := ⟨A, h15, h155, h138⟩
  have h157 : OS X A Y h := «lemma:planeseparation» X g A Y h h154 h156
  obtain ⟨m, h158⟩ := «proposition:10» A Y h132
  have h159 : BE A m Y := h158.1
  have h160 : IC m J := «proposition:III.02» J G P Q A Y m h1 h2 h49 h159
  have h161 : CO A m Y := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h159))))
  have h162 : CO A Y m := («lemma:collinearorder» A m Y h161).2.2.2.1
  have h163 : NE A m := («lemma:betweennotequal» A m Y h159).2.1
  have h164 : NC A m g := «lemma:NChelper» A Y g A m h138 h155 h162 h163
  have h165 : NE m g := («lemma:NCdistinct» A m g h164).2.1
  have h166 : NE g m := «lemma:inequalitysymmetric» m g h165
  obtain ⟨i, Z, h167⟩ := «postulate:line-circle» J G P Q m g h1 h160 h166
  have h168 : BE g m Z := h167.2.1
  have h169 : ON Z J := h167.2.2.2.1
  have h170 : OS g A Y Z := ⟨m, h168, h162, h138⟩
  have h171 : OS Z A Y g := «lemma:oppositesidesymmetric» g A Y Z h170
  have h172 : NE Y A := «lemma:inequalitysymmetric» A Y h132
  have h173 : EA h A Y A X Y := («proposition:III.32» J G P Q g h A Y X Z h1 h22 h15 h49 h172 h69 h157 h169 h171).1
  have h174 : EA A X Y h A Y := «lemma:equalanglessymmetric» h A Y A X Y h173
  have h175 : EA A X Y D E F := «lemma:equalanglestransitive» A X Y h A Y D E F h174 h95
  obtain ⟨e, o, p, h176⟩ := id h125
  have h177 : NC g h X := h176.2.2.2.2.1
  have h178 : CO g h A := («lemma:collinearorder» h g A h106).1
  have h179 : h = h := «cn:equalityreflexive» h
  have h180 : CO g h h := Or.inr (Or.inr (Or.inl h179))
  have h181 : NC A h X := «lemma:NChelper» g h X A h h177 h178 h180 h11
  have h182 : NC X A h := («lemma:NCorder» A h X h181).2.2.1
  have h183 : RT h A X X A g := «proposition:13» g A h X h15 h182
  have h184 : RT X A g h A X := «lemma:RTsymmetric» h A X X A g h183
  have h185 : RT D F E h A X := «lemma:RTcongruence» X A g h A X D F E h184 h101
  have h186 : NE E D := («lemma:NCdistinct» E F D h117).2.2.1
  obtain ⟨r, h187⟩ := «lemma:extension» E D E D h186 h186
  have h188 : BE E D r := h187.1
  have h189 : NC F E D := («lemma:NCorder» E F D h117).1
  have h190 : TR F E D := h189
  have h191 : AS D F E F E D F D r := «proposition:32» F E D r h190 h188
  have h192 : AO F E D h A X := «lemma:fivehelper» D F E F E D F D r h A X h191 h185
  have h193 : NC D E F := («lemma:NCorder» E F D h117).2.2.1
  have h194 : EA D E F F E D := «lemma:ABCequalsCBA» D E F h193
  have h195 : AO D E F h A X := «lemma:angleorderrespectscongruence2» F E D h A X D E F h192 h194
  have h196 : AO h A Y h A X := «lemma:angleorderrespectscongruence2» D E F h A X h A Y h195 h95
  have h197 : SS Y X h g := «lemma:samesideflip» Y X g h h89
  have h198 : CO h g A := («lemma:collinearorder» g h A h178).1
  have h199 : SS Y X h A := «lemma:samesidecollinear» Y X h g A h197 h198 h12
  have h200 : SS Y X A h := «lemma:samesideflip» Y X h A h199
  have h201 : (BE A h h) ∨ (h = h) ∨ (BE A h h) := h75
  have h202 : RA A h h := «lemma:ray4» A h h (Or.inr (Or.inl h179)) h11
  have h203 : X = X := «cn:equalityreflexive» X
  have h204 : NE A X := («lemma:NCdistinct» A h X h181).2.2.1
  have h205 : (BE A X X) ∨ (X = X) ∨ (BE A X X) := Or.inr (Or.inl h203)
  have h206 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl h203)) h204
  obtain ⟨v, h207⟩ := «lemma:crossbar2» h A Y X h X h196 h200 h202 h206
  have h208 : BE X v h := h207.1
  have h209 : RA A Y v := h207.2
  have h210 : NC A X h := («lemma:NCorder» X A h h182).1
  have h211 : SS h h A X := «lemma:samesidereflexive» A X h h210
  have h212 : CO A X X := Or.inr (Or.inr (Or.inl h203))
  have h213 : NE X h := («lemma:NCdistinct» A X h h210).2.1
  have h214 : (BE X v h) ∨ (v = h) ∨ (BE X h v) := Or.inl h208
  have h215 : RA X h v := «lemma:ray4» X v h (Or.inl h208) h213
  have h216 : SS h v A X := «lemma:sameside2» h h A X X v h211 h212 h215
  obtain ⟨H, B, C, h217⟩ := id h216
  have h218 : NC A X v := h217.2.2.2.2.2
  have h219 : SS v v A X := «lemma:samesidereflexive» A X v h218
  have h220 : A = A := «cn:equalityreflexive» A
  have h221 : CO A A X := Or.inl h220
  have h222 : RA A v Y := «lemma:ray5» A Y v h209
  have h223 : SS v Y A X := «lemma:sameside2» v v A X A Y h219 h221 h222
  have h224 : SS Y v A X := («lemma:samesidesymmetric» v Y A X h223).1
  have h225 : SS v h A X := («lemma:samesidesymmetric» h v A X h216).1
  have h226 : SS Y h A X := «lemma:samesidetransitive» Y v A X h h224 h225
  have h227 : CO A X A := Or.inr (Or.inl h220)
  have h228 : OS h A X g := ⟨A, h14, h227, h210⟩
  have h229 : OS Y A X g := «lemma:planeseparation» Y h A X g h226 h228
  obtain ⟨n, h230⟩ := «proposition:10» A X h204
  have h231 : BE A n X := h230.1
  have h232 : IC n J := «proposition:III.02» J G P Q A X n h1 h2 h69 h231
  have h233 : CO A n X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h231))))
  have h234 : CO A X n := («lemma:collinearorder» A n X h233).2.2.2.1
  have h235 : NE A n := («lemma:betweennotequal» A n X h231).2.1
  have h236 : NC A n h := «lemma:NChelper» A X h A n h210 h227 h234 h235
  have h237 : NE n h := («lemma:NCdistinct» A n h h236).2.1
  have h238 : NE h n := «lemma:inequalitysymmetric» n h h237
  obtain ⟨j, W, h239⟩ := «postulate:line-circle» J G P Q n h h1 h232 h238
  have h240 : BE h n W := h239.2.1
  have h241 : ON W J := h239.2.2.2.1
  have h242 : OS h A X W := ⟨n, h240, h234, h210⟩
  have h243 : OS W A X h := «lemma:oppositesidesymmetric» h A X W h242
  have h244 : NE X A := «lemma:inequalitysymmetric» A X h204
  have h245 : EA g A X A Y X := («proposition:III.32» J G P Q h g A X Y W h1 h21 h14 h69 h244 h49 h229 h241 h243).1
  have h246 : EA A Y X g A X := «lemma:equalanglessymmetric» g A X A Y X h245
  have h247 : EA A Y X D F E := «lemma:equalanglestransitive» A Y X g A X D F E h246 h102
  have h248 : EA D E F A X Y := «lemma:equalanglessymmetric» A X Y D E F h175
  have h249 : NC A X Y := «lemma:equalanglesNC» D E F A X Y h248
  have h250 : NC X Y A := («lemma:NCorder» A X Y h249).2.1
  have h251 : TR X Y A := h250
  obtain ⟨d, h252⟩ := «lemma:extension» Y A Y A h172 h172
  have h253 : BE Y A d := h252.1
  have h254 : AS A X Y X Y A X A d := «proposition:32» X Y A d h251 h253
  have h255 : EA X Y A A Y X := «lemma:ABCequalsCBA» X Y A h250
  have h256 : EA X Y A D F E := «lemma:equalanglestransitive» X Y A A Y X D F E h255 h247
  have h257 : EA X Y A E F D := «lemma:equalanglestransitive» X Y A D F E E F D h256 h122
  have h258 : EA E F D X Y A := «lemma:equalanglessymmetric» X Y A E F D h257
  have h259 : EA E D q X A d := «lemma:angleaddition» D E F E F D E D q A X Y X Y A X A d h119 h248 h258 h254
  have h260 : CO F D q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h116))))
  have h261 : D = D := «cn:equalityreflexive» D
  have h262 : CO F D D := Or.inr (Or.inr (Or.inl h261))
  have h263 : NE D q := («lemma:betweennotequal» F D q h116).1
  have h264 : NE q D := «lemma:inequalitysymmetric» D q h263
  have h265 : NC F D E := («lemma:NCorder» D F E h121).1
  have h266 : NC q D E := «lemma:NChelper» F D E q D h265 h260 h262 h264
  have h267 : NC E D q := («lemma:NCorder» q D E h266).2.2.2.2
  have h268 : EA q D E E D q := «lemma:ABCequalsCBA» q D E h266
  have h269 : CO Y A d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h253))))
  have h270 : CO Y A A := Or.inr (Or.inr (Or.inl h220))
  have h271 : NE A d := («lemma:betweennotequal» Y A d h253).1
  have h272 : NE d A := «lemma:inequalitysymmetric» A d h271
  have h273 : NC Y A X := («lemma:NCorder» X Y A h250).2.1
  have h274 : NC d A X := «lemma:NChelper» Y A X d A h273 h269 h270 h272
  have h275 : NC X A d := («lemma:NCorder» d A X h274).2.2.2.2
  have h276 : EA X A d d A X := «lemma:ABCequalsCBA» X A d h275
  have h277 : EA q D E X A d := «lemma:equalanglestransitive» q D E E D q X A d h268 h259
  have h278 : EA q D E d A X := «lemma:equalanglestransitive» q D E X A d d A X h277 h276
  have h279 : NE D E := («lemma:NCdistinct» D E F h193).1
  have h280 : E = E := «cn:equalityreflexive» E
  have h281 : (BE D E E) ∨ (E = E) ∨ (BE D E E) := Or.inr (Or.inl h280)
  have h282 : RA D E E := «lemma:ray4» D E E (Or.inr (Or.inl h280)) h279
  have h283 : BE q D F := «axiom:betweennesssymmetry» F D q h116
  have h284 : SU q D E E F := ⟨h282, h283⟩
  have h285 : NE A X := («lemma:NCdistinct» A X Y h249).1
  have h286 : X = X := «cn:equalityreflexive» X
  have h287 : (BE A X X) ∨ (X = X) ∨ (BE A X X) := h205
  have h288 : RA A X X := «lemma:ray4» A X X (Or.inr (Or.inl h286)) h285
  have h289 : BE d A Y := «axiom:betweennesssymmetry» Y A d h253
  have h290 : SU d A X X Y := ⟨h288, h289⟩
  have h291 : EA E D F X A Y := «lemma:supplements» q D E d A X E F X Y h278 h284 h290
  have h292 : EA X A Y E D F := «lemma:equalanglessymmetric» E D F X A Y h291
  have h293 : (ON X J) ∧ (ON Y J) ∧ (EA A X Y D E F) ∧ (EA A Y X D F E) ∧ (EA X A Y E D F) := ⟨h69, h49, h175, h247, h292⟩
  exact ⟨X, Y, h293⟩

end Euclid
