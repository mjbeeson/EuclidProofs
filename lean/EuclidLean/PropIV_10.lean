import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_angleaddition2
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_doublesum
import EuclidLean.L_doublesum2
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_lessthantransitive
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_rectanglerotate
import EuclidLean.L_sumofequalsisdouble
import EuclidLean.L_trichotomy2
import EuclidLean.Prop05
import EuclidLean.Prop06
import EuclidLean.Prop10
import EuclidLean.Prop32
import EuclidLean.Prop34
import EuclidLean.PropII_11
import EuclidLean.PropIII_02
import EuclidLean.PropIII_32
import EuclidLean.PropIII_37
import EuclidLean.PropIV_1
import EuclidLean.PropIV_5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.10» (A B : 𝕄) (h1 : NE A B) :
    ∃ X, (IS A B X) ∧ (DA A B X B A X) ∧ (DA A X B B A X) := by
  obtain ⟨C, U, V, W, Y, h2⟩ := «proposition:II.11» A B h1
  have h3 : BE A C B := h2.1
  have h4 : RE C B U V := h2.2.1
  have h5 : EE B U A B := h2.2.2.1
  have h6 : SQ A C W Y := h2.2.2.2.1
  have h7 : EF C B U V A C W Y := h2.2.2.2.2
  obtain ⟨J, h8⟩ := «postulate:Euclid3» A B h1
  have h9 : EE A B A B := «cn:congruencereflexive» A B
  have h10 : ON B J := ⟨A, B, A, h8, h9, h1⟩
  have h11 : NE B A := «lemma:inequalitysymmetric» A B h1
  obtain ⟨E, h12⟩ := «lemma:extension» B A A B h11 h1
  have h13 : BE B A E := h12.1
  have h14 : EE A E A B := h12.2
  have h15 : ON E J := ⟨A, B, A, h8, h14, h1⟩
  have h16 : BE E A B := «axiom:betweennesssymmetry» B A E h13
  have h17 : NE A C := («lemma:betweennotequal» A C B h3).2.1
  have h18 : EE A C A C := «cn:congruencereflexive» A C
  have h19 : LT A C A B := ⟨C, h3, h18⟩
  have h20 : EE E A A B := («lemma:congruenceflip» A E A B h14).2.1
  have h21 : LT A B E B := ⟨A, h16, h20⟩
  have h22 : LT A C E B := «lemma:lessthantransitive» A C A B E B h19 h21
  have h23 : ¬(LT E B A C) := «lemma:trichotomy2» A C E B h22
  obtain ⟨D, h24⟩ := «proposition:IV.1» J A A B E B A C h8 h15 h10 h16 h17 h23
  have h25 : ON D J := h24.1
  have h26 : EE B D A C := h24.2
  have h27 : EE A C B D := «lemma:congruencesymmetric» B D A C h26
  have h28 : EE A D A B := «axiom:circle-center-radius» J A A B D h8 h25
  have h29 : NE A D := «lemma:centernotoncircle» J A A B D h8 h25
  have h30 : NE B D := «axiom:nocollapse» A C B D h17 h27
  have h36 : ¬(BE A B D) := by
    intro h31
    have h32 : EE A B A B := h9
    have h33 : LT A B A D := ⟨B, h31, h32⟩
    have h34 : LT A B A B := «lemma:lessthancongruence» A B A D A B h33 h28
    have h35 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h34
    exact h35 h34
  have h42 : ¬(BE A D B) := by
    intro h37
    have h38 : EE A D A D := «cn:congruencereflexive» A D
    have h39 : LT A D A B := ⟨D, h37, h38⟩
    have h40 : LT A B A B := «lemma:lessthancongruence2» A D A B A B h39 h28
    have h41 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h40
    exact h41 h40
  have h51 : ¬(BE B A D) := by
    intro h43
    have h44 : EE B A B A := «cn:congruencereflexive» B A
    have h45 : LT B A B D := ⟨A, h43, h44⟩
    have h46 : LT B A A C := «lemma:lessthancongruence» B A B D A C h45 h26
    have h47 : EE B A A B := «cn:equalityreverse» B A
    have h48 : LT A B A C := «lemma:lessthancongruence2» B A A C A B h46 h47
    have h49 : LT A B A B := «lemma:lessthantransitive» A B A C A B h48 h19
    have h50 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h49
    exact h50 h49
  have h52 : NC A B D := ⟨h1, h29, h30, h36, h42, h51⟩
  have h53 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h3)))))
  have h54 : A = A := «cn:equalityreflexive» A
  have h55 : CO A B A := Or.inr (Or.inl h54)
  have h56 : NC A C D := «lemma:NChelper» A B D A C h52 h55 h53 h17
  obtain ⟨O, K, h57⟩ := «proposition:IV.5» A C D h56
  have h58 : CI K O O A := h57.1
  have h59 : ON C K := h57.2.1
  have h60 : ON D K := h57.2.2.1
  have h61 : NE O C := «lemma:centernotoncircle» K O O A C h58 h59
  have h62 : EE O A O C := h57.2.2.2.1
  have h63 : EE O C O A := «lemma:congruencesymmetric» O A O C h62
  have h64 : NE O A := «axiom:nocollapse» O C O A h61 h63
  have h65 : EE O A O A := «cn:congruencereflexive» O A
  have h66 : ON A K := ⟨O, A, O, h58, h65, h64⟩
  have h67 : RE B U V C := «lemma:rectanglerotate» C B U V h4
  have h68 : PG C B U V := «lemma:rectangleparallelogram» C B U V h4
  have h69 : (EE C V B U) ∧ (EE C B V U) ∧ (EA B C V V U B) ∧ (EA C V U U B C) ∧ (TC B C V V U B) := «proposition:34» C B U V h68
  have h70 : EE C B V U := h69.2.1
  have h71 : EE V U C B := «lemma:congruencesymmetric» C B V U h70
  have h72 : EE U V B C := («lemma:congruenceflip» V U C B h71).1
  have h73 : EF A C W Y C B U V := «axiom:EFsymmetric» C B U V A C W Y h7
  have h74 : EF A C W Y B U V C := («axiom:EFpermutation» A C W Y C B U V h73).1
  have h75 : EF B U V C A C W Y := «axiom:EFsymmetric» A C W Y B U V C h74
  have h76 : TA B D K D := «proposition:III.37» K O O A A C D B B U V C A C W Y h58 h66 h59 h60 h3 h67 h5 h72 h6 h27 h75
  obtain ⟨g, h, i, j, h77⟩ := id h76
  have h78 : BE B D j := h77.2.2.1
  have h79 : ¬(LC B j K) := h77.2.2.2.1
  have h80 : j = j := «cn:equalityreflexive» j
  have h81 : CO B j j := Or.inr (Or.inr (Or.inl h80))
  have h82 : NE B j := («lemma:betweennotequal» B D j h78).2.2
  have h83 : TA B j K D := ⟨O, O, A, j, h58, h60, h78, h79, h81, h82⟩
  have h84 : NC D C A := («lemma:NCorder» A C D h56).2.2.2.2
  have h85 : NE C D := («lemma:NCdistinct» A C D h56).2.1
  have h86 : NE D C := «lemma:inequalitysymmetric» C D h85
  obtain ⟨M, h87⟩ := «proposition:10» D C h86
  have h88 : BE D M C := h87.1
  have h89 : IC M K := «proposition:III.02» K O O A D C M h58 h60 h59 h88
  have h90 : D = D := «cn:equalityreflexive» D
  have h91 : CO D C D := Or.inr (Or.inl h90)
  have h92 : CO D M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h88))))
  have h93 : CO D C M := («lemma:collinearorder» D M C h92).2.2.2.1
  have h94 : NE D M := («lemma:betweennotequal» D M C h88).2.1
  have h95 : NC D M A := «lemma:NChelper» D C A D M h84 h91 h93 h94
  have h96 : NE M A := («lemma:NCdistinct» D M A h95).2.1
  have h97 : NE A M := «lemma:inequalitysymmetric» M A h96
  obtain ⟨q, p, h98⟩ := «postulate:line-circle» K O O A M A h58 h89 h97
  have h99 : BE A M p := h98.2.1
  have h100 : ON p K := h98.2.2.2.1
  have h101 : OS A D C p := ⟨M, h99, h93, h84⟩
  have h102 : C = C := «cn:equalityreflexive» C
  have h103 : CO D C C := Or.inr (Or.inr (Or.inl h102))
  have h104 : OS A D C B := ⟨C, h3, h103, h84⟩
  have h105 : OS p D C A := «lemma:oppositesidesymmetric» A D C p h101
  obtain ⟨k, h106⟩ := id h105
  have h107 : NC D C p := h106.2.2
  have h108 : OS B D C A := «lemma:oppositesidesymmetric» A D C B h104
  obtain ⟨l, h109⟩ := id h108
  have h110 : NC D C B := h109.2.2
  have h111 : BE p M A := «axiom:betweennesssymmetry» A M p h99
  have h112 : BE B C A := «axiom:betweennesssymmetry» A C B h3
  have h113 : SS p B D C := ⟨A, M, C, h93, h103, h111, h112, h107, h110⟩
  have h114 : OS B D C j := ⟨D, h78, h91, h110⟩
  have h115 : OS p D C j := «lemma:planeseparation» p B D C j h113 h114
  have h116 : (EA j D C D p C) ∧ (EA B D C D A C) := «proposition:III.32» K O O A B j D C p A h58 h83 h78 h59 h85 h100 h115 h66 h104
  have h117 : EA B D C D A C := h116.2
  have h118 : NC D A C := («lemma:NCorder» A C D h56).2.2.1
  have h119 : TR D A C := h118
  have h120 : AS C D A D A C D C B := «proposition:32» D A C B h119 h3
  have h121 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h122 : CO A C C := Or.inr (Or.inr (Or.inl h102))
  have h123 : NE B C := («lemma:betweennotequal» B C A h112).2.1
  have h124 : NC B C D := «lemma:NChelper» A C D B C h56 h121 h122 h123
  have h125 : NC B D C := («lemma:NCorder» D C B h110).2.2.1
  have h126 : EA B D C B D C := «lemma:equalanglesreflexive» B D C h125
  have h127 : NC C D A := («lemma:NCorder» D C A h84).1
  have h128 : EA C D A C D A := «lemma:equalanglesreflexive» C D A h127
  have h129 : AS B D C C D A B D A := ⟨C, h126, h128, h112⟩
  have h130 : AS D A C C D A D C B := («lemma:anglesumcommutative» C D A D A C D C B h120).2
  have h131 : EA B D A D C B := «lemma:angleaddition» B D C C D A B D A D A C C D A D C B h129 h117 h128 h130
  have h132 : EE A D A B := h28
  have h133 : EE A B A D := «lemma:congruencesymmetric» A D A B h132
  have h134 : TR A B D := h52
  have h135 : IS A B D := ⟨h134, h133⟩
  have h136 : EA A B D A D B := «proposition:05» A B D h135
  have h137 : (BE B C A) ∨ (A = C) ∨ (BE B A C) := Or.inl h112
  have h138 : RA B A C := «lemma:ray4» B C A (Or.inl h112) h11
  have h139 : D = D := h90
  have h140 : NE D B := «lemma:inequalitysymmetric» B D h30
  have h141 : (BE B D D) ∨ (D = D) ∨ (BE B D D) := Or.inr (Or.inl h90)
  have h142 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h139)) h30
  have h143 : EA A B D A B D := «lemma:equalanglesreflexive» A B D h52
  have h144 : EA A B D C B D := «lemma:equalangleshelper» A B D A B D C D h143 h138 h142
  have h145 : NC D B C := («lemma:NCorder» B D C h125).1
  have h146 : EA D B C C B D := «lemma:ABCequalsCBA» D B C h145
  have h147 : EA C B D A B D := «lemma:equalanglessymmetric» A B D C B D h144
  have h148 : NC A D B := («lemma:NCorder» A B D h52).2.2.2.1
  have h149 : EA A D B B D A := «lemma:ABCequalsCBA» A D B h148
  have h150 : EA D B C A B D := «lemma:equalanglestransitive» D B C C B D A B D h146 h147
  have h151 : EA D B C A D B := «lemma:equalanglestransitive» D B C A B D A D B h150 h136
  have h152 : EA D B C B D A := «lemma:equalanglestransitive» D B C A D B B D A h151 h149
  have h153 : EA D B C D C B := «lemma:equalanglestransitive» D B C B D A D C B h152 h131
  have h154 : TR D B C := h145
  have h155 : EE D B D C := «proposition:06» D B C h154 h153
  have h156 : EE C A A C := «cn:equalityreverse» C A
  have h157 : EE C A B D := «lemma:congruencetransitive» C A A C B D h156 h27
  have h158 : EE B D D B := «cn:equalityreverse» B D
  have h159 : EE C A D B := «lemma:congruencetransitive» C A B D D B h157 h158
  have h160 : EE C A D C := «lemma:congruencetransitive» C A D B D C h159 h155
  have h161 : EE C A C D := («lemma:congruenceflip» C A D C h160).2.2
  have h162 : NC C A D := («lemma:NCorder» A C D h56).1
  have h163 : TR C A D := h162
  have h164 : IS C A D := ⟨h163, h161⟩
  have h165 : EA C A D C D A := «proposition:05» C A D h164
  have h166 : EA D A C C A D := «lemma:ABCequalsCBA» D A C h118
  have h167 : EA D A C C D A := «lemma:equalanglestransitive» D A C C A D C D A h166 h165
  have h168 : DA D C B D A C := «lemma:sumofequalsisdouble» D A C C D A D C B h167 h130
  have h169 : AS D A C D A C D C B := «lemma:doublesum2» D C B D A C h168
  have h170 : (BE A C B) ∨ (B = C) ∨ (BE A B C) := Or.inl h3
  have h171 : RA A B C := «lemma:ray4» A C B (Or.inl h3) h1
  have h172 : (BE A D D) ∨ (D = D) ∨ (BE A D D) := Or.inr (Or.inl h90)
  have h173 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl h139)) h29
  have h174 : NC B A D := («lemma:NCorder» A B D h52).1
  have h175 : EA B A D B A D := «lemma:equalanglesreflexive» B A D h174
  have h176 : EA B A D C A D := «lemma:equalangleshelper» B A D B A D C D h175 h171 h173
  have h177 : EA C A D B A D := «lemma:equalanglessymmetric» B A D C A D h176
  have h178 : EA D A C B A D := «lemma:equalanglestransitive» D A C C A D B A D h166 h177
  have h179 : AS B A D B A D D C B := «lemma:anglesumrespectscongruence» D A C D A C D C B B A D B A D h169 h178 h178
  have h180 : EA D C B B D A := «lemma:equalanglessymmetric» B D A D C B h131
  have h181 : NC B D A := («lemma:NCorder» A B D h52).2.1
  have h182 : EA B D A A D B := «lemma:ABCequalsCBA» B D A h181
  have h183 : EA A D B A B D := «lemma:equalanglessymmetric» A B D A D B h136
  have h184 : EA D C B A D B := «lemma:equalanglestransitive» D C B B D A A D B h180 h182
  have h185 : EA D C B A B D := «lemma:equalanglestransitive» D C B A D B A B D h184 h183
  have h186 : AS B A D B A D A B D := «lemma:angleaddition2» B A D B A D D C B A B D h179 h185
  have h187 : DA A B D B A D := «lemma:doublesum» B A D A B D h186
  have h188 : AS B A D B A D A D B := «lemma:angleaddition2» B A D B A D A B D A D B h186 h136
  have h189 : DA A D B B A D := «lemma:doublesum» B A D A D B h188
  have h190 : (IS A B D) ∧ (DA A B D B A D) ∧ (DA A D B B A D) := ⟨h135, h187, h189⟩
  exact ⟨D, h190⟩

end Euclid
