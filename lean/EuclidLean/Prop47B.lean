import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_8_2
import EuclidLean.L_8_7
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_PGflip
import EuclidLean.L_angleaddition
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesideflip
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_righttogether
import EuclidLean.L_samesidesymmetric
import EuclidLean.L_squareparallelogram
import EuclidLean.Prop04
import EuclidLean.Prop34
import EuclidLean.Prop41
import EuclidLean.Prop47A

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47B» (A B C F G E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ A B F G) (h4 : OS G B A C) (h5 : SQ B C E D) (h6 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (BE Y X A) ∧ (RR D Y A) ∧ (EF A B F G B X Y D) := by
  obtain ⟨M, L, h7⟩ := «proposition:47A» A B C E D h1 h2 h5 h6
  have h8 : PG B M L D := h7.1
  have h9 : BE B M C := h7.2.1
  have h10 : PG M C E L := h7.2.2.1
  have h11 : BE D L E := h7.2.2.2.1
  have h12 : BE L M A := h7.2.2.2.2.1
  have h13 : RR D L A := h7.2.2.2.2.2
  obtain ⟨N, h14⟩ := id h6
  have h15 : RR G A B := h3.2.2.2.1
  have h16 : BE G A C := («lemma:righttogether» G A B C h15 h2 h4).2
  have h17 : RR A B F := h3.2.2.2.2.1
  have h18 : RR F B A := «lemma:8.2» A B F h17
  have h19 : RR D B C := h5.2.2.2.1
  have h20 : NC A B C := h1
  have h21 : PG A B F G := «lemma:squareparallelogram» A B F G h3
  have h22 : PR A B F G := h21.1
  have h23 : PR A B G F := («lemma:parallelflip» A B F G h22).2.1
  have h24 : TP A B G F := «lemma:paralleldef2B» A B G F h23
  have h25 : SS G F A B := h24.2.2.2
  have h26 : SS F G A B := («lemma:samesidesymmetric» G F A B h25).1
  have h27 : OS G A B C := «lemma:oppositesideflip» G B A C h4
  have h28 : OS F A B C := «lemma:planeseparation» F G A B C h26 h27
  obtain ⟨a, h29⟩ := id h28
  have h30 : BE F a C := h29.1
  have h31 : CO A B a := h29.2.1
  have h32 : CO B A a := («lemma:collinearorder» A B a h31).1
  have h33 : PR A G B F := h21.2
  have h34 : PR A G F B := («lemma:parallelflip» A G B F h33).2.1
  have h35 : CO G A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h36 : CO A G C := («lemma:collinearorder» G A C h35).1
  have h37 : NE G C := («lemma:betweennotequal» G A C h16).2.2
  have h38 : NE C G := «lemma:inequalitysymmetric» G C h37
  have h39 : PR F B A G := «lemma:parallelsymmetric» A G F B h34
  have h40 : PR F B C G := «lemma:collinearparallel» F B A G C h39 h36 h38
  have h41 : PR F B G C := («lemma:parallelflip» F B C G h40).2.1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h42'⟩ := id h41
  have h42 : ¬(ME F B G C) := h42'.2.2.2.2.2.2.2.2.1
  have h43 : NE A C := («lemma:NCdistinct» A B C h20).2.2.1
  have h44 : NC A B F := («lemma:parallelNC» A B F G h22).1
  have h45 : NE F A := («lemma:NCdistinct» A B F h44).2.2.2.2.2
  have h46 : NE F B := («lemma:NCdistinct» A B F h44).2.2.2.2.1
  have h47 : B = B := «cn:equalityreflexive» B
  have h48 : CO F B B := Or.inr (Or.inr (Or.inl h47))
  have h49 : (CO F B B) ∧ (CO G A C) ∧ (NE F B) ∧ (NE G C) ∧ (NE F A) ∧ (NE A C) ∧ (¬(ME F B G C)) ∧ (BE F a C) ∧ (CO B A a) := ⟨h48, h35, h46, h37, h45, h43, h42, h30, h32⟩
  have h50 : BE B a A := «lemma:collinearbetween» F B B G A C a h48 h35 h46 h37 h46 h43 h42 h30 h32
  have h51 : NE B a := («lemma:betweennotequal» B a A h50).2.1
  have h52 : RA B a A := «lemma:ray4» B A a (Or.inr (Or.inr (h50))) h51
  have h53 : NE B F := «lemma:inequalitysymmetric» F B h46
  have h54 : F = F := «cn:equalityreflexive» F
  have h55 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl h54)) h53
  have h56 : NC A B F := («lemma:parallelNC» A B F G h22).1
  have h57 : NC F B A := («lemma:NCorder» A B F h56).2.2.2.2
  have h58 : EA F B A F B A := «lemma:equalanglesreflexive» F B A h57
  have h59 : RA B A a := «lemma:ray5» B a A h52
  have h60 : EA F B A F B a := «lemma:equalangleshelper» F B A F B A F a h58 h55 h59
  have h61 : NE B C := («lemma:NCdistinct» A B C h20).2.1
  have h62 : C = C := «cn:equalityreflexive» C
  have h63 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h62)) h61
  have h64 : EA A B C A B C := «lemma:equalanglesreflexive» A B C h20
  have h65 : EA A B C a B C := «lemma:equalangleshelper» A B C A B C a C h64 h59 h63
  have h66 : AS F B A A B C F B C := ⟨a, h60, h65, h30⟩
  have h67 : OS D C B A := h6
  obtain ⟨c, h68⟩ := id h67
  have h69 : BE D c A := h68.1
  have h70 : CO C B c := h68.2.1
  have h71 : NC C B D := h14.2.2
  have h72 : SQ B C E D := h5
  have h73 : PG B C E D := «lemma:squareparallelogram» B C E D h72
  have h74 : PR B D C E := h73.2
  have h75 : PR C E B D := «lemma:parallelsymmetric» B D C E h74
  have h76 : PR C E D B := («lemma:parallelflip» C E B D h75).2.1
  have h77 : CO B C c := («lemma:collinearorder» C B c h70).1
  have h78 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h79 : CO C B M := («lemma:collinearorder» B M C h78).2.2.1
  have h80 : CO C B c := («lemma:collinearorder» B C c h77).1
  have h81 : NE C B := («lemma:NCdistinct» C B D h71).1
  have h82 : CO B M c := «lemma:collinear4» C B M c h79 h80 h81
  have h83 : PG B M L D := h7.1
  have h84 : PR B D M L := h83.2
  have h85 : CO L M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
  have h86 : CO M L A := («lemma:collinearorder» L M A h85).1
  have h87 : NE L A := («lemma:betweennotequal» L M A h12).2.2
  have h88 : NE A L := «lemma:inequalitysymmetric» L A h87
  have h89 : PR B D A L := «lemma:collinearparallel» B D M L A h84 h86 h88
  have h90 : B = B := «cn:equalityreflexive» B
  have h91 : PR D B L A := («lemma:parallelflip» B D A L h89).2.2
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h92'⟩ := id h91
  have h92 : ¬(ME D B L A) := h92'.2.2.2.2.2.2.2.2.1
  have h93 : NC B D L := («lemma:parallelNC» B D A L h89).2.2.2
  have h94 : NE D B := («lemma:NCdistinct» B D L h93).2.2.2.1
  have h95 : NE M A := («lemma:betweennotequal» L M A h12).1
  have h96 : NE L M := («lemma:betweennotequal» L M A h12).2.1
  have h97 : D = D := «cn:equalityreflexive» D
  have h98 : CO D B B := Or.inr (Or.inr (Or.inl h90))
  have h99 : (CO D B B) ∧ (CO L M A) ∧ (NE D B) ∧ (NE L M) ∧ (NE D B) ∧ (NE M A) ∧ (¬(ME D B L A)) ∧ (BE D c A) ∧ (CO B M c) := ⟨h98, h85, h94, h96, h94, h95, h92, h69, h82⟩
  have h100 : BE B c M := «lemma:collinearbetween» D B B L M A c h98 h85 h94 h87 h94 h95 h92 h69 h82
  have h101 : BE B c C := «lemma:3.6b» B c M C h100 h9
  have h102 : NC D B A := («lemma:parallelNC» D B L A h91).2.2.2
  have h111 : NE B c := by
    intro h103
    have h104 : CO D B c := Or.inr (Or.inr (Or.inl h103))
    have h105 : CO D c A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h69))))
    have h106 : CO c D B := («lemma:collinearorder» D B c h104).2.2.1
    have h107 : CO c D A := («lemma:collinearorder» D c A h105).1
    have h108 : NE D c := («lemma:betweennotequal» D c A h69).2.1
    have h109 : NE c D := «lemma:inequalitysymmetric» D c h108
    have h110 : CO D B A := «lemma:collinear4» c D B A h106 h107 h109
    exact nc_co_false h102 h110
  have h112 : RA B c C := «lemma:ray4» B C c (Or.inr (Or.inr (h101))) h111
  have h113 : RA B C c := «lemma:ray5» B c C h112
  have h114 : NC C B A := («lemma:NCorder» A B C h20).2.2.2.2
  have h115 : EA C B A C B A := «lemma:equalanglesreflexive» C B A h114
  have h116 : A = A := «cn:equalityreflexive» A
  have h117 : NE B A := («lemma:NCdistinct» C B A h114).2.1
  have h118 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h116)) h117
  have h119 : EA C B A c B A := «lemma:equalangleshelper» C B A C B A c A h115 h113 h118
  have h120 : NC C D B := («lemma:parallelNC» C E D B h76).2.1
  have h121 : NC D B C := («lemma:NCorder» C D B h120).2.1
  have h122 : EA D B C D B C := «lemma:equalanglesreflexive» D B C h121
  have h123 : NE B D := «lemma:inequalitysymmetric» D B h94
  have h124 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl h97)) h123
  have h125 : EA D B C D B c := «lemma:equalangleshelper» D B C D B C D c h122 h124 h113
  have h126 : AS D B C C B A D B A := ⟨c, h125, h119, h69⟩
  have h127 : AS F B A A B C F B C := h66
  have h128 : AS D B C C B A D B A := h126
  have h129 : EA F B A D B C := «lemma:Euclid4» F B A D B C h18 h19
  have h130 : EA A B C C B A := «lemma:ABCequalsCBA» A B C h20
  have h131 : EA F B C D B A := «lemma:angleaddition» F B A A B C F B C D B C C B A D B A h127 h129 h130 h128
  have h132 : EA D B A F B C := «lemma:equalanglessymmetric» F B C D B A h131
  have h138 : NC C B F := by
    have hf : (CO C B F) → False := by
      intro h133
      have h134 : RR F B A := h18
      have h135 : CO F B C := («lemma:collinearorder» C B F h133).2.2.2.2
      have h136 : RR C B A := «lemma:collinearright» F B A C h134 h135 h81
      have h137 : ¬(RR C B A) := «lemma:8.7» B A C h2
      exact h137 h136
    exact nc_of_not_co hf
  have h139 : NC F B C := («lemma:NCorder» C B F h138).2.2.2.2
  have h140 : EA F B C C B F := «lemma:ABCequalsCBA» F B C h139
  have h141 : EA D B A C B F := «lemma:equalanglestransitive» D B A F B C C B F h132 h140
  have h142 : EE A B B F := h3.2.1
  have h143 : EE A B F B := («lemma:congruenceflip» A B B F h142).2.2
  have h144 : EE F B A B := «lemma:congruencesymmetric» A B F B h143
  have h145 : EE B F B A := («lemma:congruenceflip» F B A B h144).1
  have h146 : EE B A B F := «lemma:congruencesymmetric» B F B A h145
  have h147 : EE B C D B := h72.2.2.1
  have h148 : EE D B B C := «lemma:congruencesymmetric» B C D B h147
  have h149 : EE B D B C := («lemma:congruenceflip» D B B C h148).2.1
  have h150 : (EE D A C F) ∧ (EA B D A B C F) ∧ (EA B A D B F C) := «proposition:04» B D B C A F h149 h146 h141
  have h151 : EE D A C F := h150.1
  have h152 : EE A D F C := («lemma:congruenceflip» D A C F h151).1
  have h153 : EA B A D B F C := h150.2.2
  have h154 : EA B F C B A D := «lemma:equalanglessymmetric» B A D B F C h153
  have h155 : NC B A D := «lemma:equalanglesNC» B F C B A D h154
  have h156 : NC A B D := («lemma:NCorder» B A D h155).1
  have h157 : TR A B D := h156
  have h158 : (EE A B F B) ∧ (EE A D F C) ∧ (EE B D B C) ∧ (TR A B D) := ⟨h143, h152, h149, h157⟩
  have h159 : TC A B D F B C := ⟨h143, h149, h152, h157⟩
  have h160 : ET A B D F B C := «axiom:congruentequal» A B D F B C h159
  have h161 : PG B M L D := h7.1
  have h162 : PR B M L D := h161.1
  have h163 : PR B D M L := h161.2
  have h164 : PR M L B D := «lemma:parallelsymmetric» B D M L h163
  have h165 : PR M B D L := («lemma:parallelflip» B M L D h162).2.2
  have h166 : PG M B D L := ⟨h165, h164⟩
  have h167 : CO M L A := («lemma:collinearorder» L M A h85).1
  have h168 : ET M B D A B D := «proposition:41» M B D L A h166 h167
  have h169 : PG A B F G := «lemma:squareparallelogram» A B F G h3
  have h170 : PG B A G F := «lemma:PGflip» A B F G h169
  have h171 : CO G A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h172 : CO A G C := («lemma:collinearorder» G A C h171).1
  have h173 : ET A B F C B F := «proposition:41» A B F G C h169 h172
  have h174 : ET A B F F B C := («axiom:ETpermutation» A B F C B F h173).2.2.2.1
  have h175 : ET F B C A B D := «axiom:ETsymmetric» A B D F B C h160
  have h176 : ET A B F A B D := «axiom:ETtransitive» A B F F B C A B D h174 h175
  have h177 : ET A B D M B D := «axiom:ETsymmetric» M B D A B D h168
  have h178 : ET A B F M B D := «axiom:ETtransitive» A B F A B D M B D h176 h177
  have h179 : TC A B F F G A := («proposition:34» B A G F h170).2.2.2.2
  have h180 : ET A B F F G A := «axiom:congruentequal» A B F F G A h179
  have h181 : PG B M L D := «lemma:PGflip» M B D L h166
  have h182 : TC M B D D L M := («proposition:34» B M L D h181).2.2.2.2
  have h183 : ET M B D D L M := «axiom:congruentequal» M B D D L M h182
  have h184 : ET F G A A B F := «axiom:ETsymmetric» A B F F G A h180
  have h185 : ET F G A A B D := «axiom:ETtransitive» F G A A B F A B D h184 h176
  have h186 : ET F G A M B D := «axiom:ETtransitive» F G A A B D M B D h185 h177
  have h187 : ET F G A D L M := «axiom:ETtransitive» F G A M B D D L M h186 h183
  have h188 : ET F G A D M L := («axiom:ETpermutation» F G A D L M h187).2.1
  have h189 : ET D M L F G A := «axiom:ETsymmetric» F G A D M L h188
  have h190 : ET D M L F A G := («axiom:ETpermutation» D M L F G A h189).2.1
  have h191 : ET F A G D M L := «axiom:ETsymmetric» D M L F A G h190
  have h192 : ET A B F D M B := («axiom:ETpermutation» A B F M B D h178).2.2.2.2
  have h193 : ET D M B A B F := «axiom:ETsymmetric» A B F D M B h192
  have h194 : ET D M B F A B := («axiom:ETpermutation» D M B A B F h193).2.2.2.2
  have h195 : ET F A B D M B := «axiom:ETsymmetric» D M B F A B h194
  obtain ⟨m, h196⟩ := «lemma:diagonalsbisect» A B F G h169
  have h197 : MI A m F := h196.1
  have h198 : MI B m G := h196.2
  have h199 : BE A m F := h197.1
  have h200 : BE B m G := h198.1
  have h201 : BE F m A := «axiom:betweennesssymmetry» A m F h199
  obtain ⟨n, h202⟩ := «lemma:diagonalsbisect» B M L D h181
  have h203 : MI B n L := h202.1
  have h204 : MI M n D := h202.2
  have h205 : BE B n L := h203.1
  have h206 : BE M n D := h204.1
  have h207 : BE D n M := «axiom:betweennesssymmetry» M n D h206
  have h208 : CO M n D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h206))))
  have h209 : CO D M n := («lemma:collinearorder» M n D h208).2.2.1
  have h210 : NC B M D := («lemma:parallelNC» B M L D h162).2.2.2
  have h211 : NC D M B := («lemma:NCorder» B M D h210).2.2.2.2
  have h212 : EF F B A G D B M L := «axiom:paste3» F A B D M B G L m n h195 h191 h200 (Or.inl h201) h205 (Or.inl h207)
  have h213 : EF F B A G B M L D := («axiom:EFpermutation» F B A G D B M L h212).1
  have h214 : EF B M L D F B A G := «axiom:EFsymmetric» F B A G B M L D h213
  have h215 : EF B M L D A B F G := («axiom:EFpermutation» B M L D F B A G h214).2.2.2.2.2.1
  have h216 : EF A B F G B M L D := «axiom:EFsymmetric» B M L D A B F G h215
  have h217 : (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (BE L M A) ∧ (RR D L A) ∧ (EF A B F G B M L D) := ⟨h8, h9, h10, h11, h12, h13, h216⟩
  exact ⟨M, L, h217⟩

end Euclid
