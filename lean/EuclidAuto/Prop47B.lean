import EuclidAuto.Basic
import EuclidAuto.L_3_6b
import EuclidAuto.L_8_2
import EuclidAuto.L_8_7
import EuclidAuto.L_Euclid4
import EuclidAuto.L_PGflip
import EuclidAuto.L_angleaddition
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_collinearright
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_righttogether
import EuclidAuto.L_squareparallelogram
import EuclidAuto.Prop04
import EuclidAuto.Prop34
import EuclidAuto.Prop41
import EuclidAuto.Prop47A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:47B» (A B C F G E D : 𝕄) (h1 : TR A B C) (h2 : RR B A C) (h3 : SQ A B F G) (h4 : OS G B A C) (h5 : SQ B C E D) (h6 : OS D C B A) :
    ∃ X Y, (PG B X Y D) ∧ (BE B X C) ∧ (PG X C E Y) ∧ (BE D Y E) ∧ (BE Y X A) ∧ (RR D Y A) ∧ (EF A B F G B X Y D) := by
  obtain ⟨M, L, h7⟩ := «proposition:47A» A B C E D h1 h2 h5 h6
  obtain ⟨N, h14⟩ := id h6
  have h15 : RR G A B := h3.2.2.2.1
  have h16 : BE G A C := («lemma:righttogether» G A B C h15 h2 h4).2
  have h17 : RR A B F := h3.2.2.2.2.1
  have h18 : RR F B A := «lemma:8.2» A B F h17
  have h19 : RR D B C := h5.2.2.2.1
  have h20 : NC A B C := h1
  have h21 : PG A B F G := «lemma:squareparallelogram» A B F G h3
  have h22 : PR A B F G := h21.1
  have h24 : TP A B G F := «lemma:paralleldef2B» A B G F (by bk)
  have h25 : SS G F A B := h24.2.2.2
  have h27 : OS G A B C := «lemma:oppositesideflip» G B A C h4
  have h28 : OS F A B C := «lemma:planeseparation» F G A B C (by bk) h27
  obtain ⟨a, h29⟩ := id h28
  have h33 : PR A G B F := h21.2
  have h35 : CO G A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h40 : PR F B C G := «lemma:collinearparallel» F B A G C (by bk) (by bk) (by bk)
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h42'⟩ := (show PR F B G C by bk)
  have h42 : ¬(ME F B G C) := h42'.2.2.2.2.2.2.2.2.1
  have h44 : NC A B F := («lemma:parallelNC» A B F G h22).1
  have h48 : CO F B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h50 : BE B a A := «lemma:collinearbetween» F B B G A C a h48 h35 (by bk) (by bk) (by bk) (by bk) h42 (by bk) (by bk)
  have h52 : RA B a A := «lemma:ray4» B A a (Or.inr (Or.inr (h50))) (by bk)
  have h55 : RA B F F := «lemma:ray4» B F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h56 : NC A B F := («lemma:parallelNC» A B F G h22).1
  have h59 : RA B A a := «lemma:ray5» B a A h52
  have h60 : EA F B A F B a := «lemma:equalangleshelper» F B A F B A F a (by bk) h55 h59
  have h63 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h65 : EA A B C a B C := «lemma:equalangleshelper» A B C A B C a C (by bk) h59 h63
  have h66 : AS F B A A B C F B C := ⟨a, h60, h65, (show BE F a C by bk)⟩
  obtain ⟨c, h68⟩ := (show OS D C B A by bk)
  have h73 : PG B C E D := «lemma:squareparallelogram» B C E D (by bk)
  have h74 : PR B D C E := h73.2
  have h78 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B M C by bk)))))
  have h82 : CO B M c := «lemma:collinear4» C B M c (by bk) (by bk) (by bk)
  have h84 : PR B D M L := (show PG B M L D by bk).2
  have h85 : CO L M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE L M A by bk)))))
  have h89 : PR B D A L := «lemma:collinearparallel» B D M L A h84 (by bk) (by bk)
  obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h92'⟩ := (show PR D B L A by bk)
  have h92 : ¬(ME D B L A) := h92'.2.2.2.2.2.2.2.2.1
  have h93 : NC B D L := («lemma:parallelNC» B D A L h89).2.2.2
  have h98 : CO D B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h100 : BE B c M := «lemma:collinearbetween» D B B L M A c h98 h85 (by bk) (by bk) (by bk) (by bk) h92 (by bk) h82
  have h101 : BE B c C := «lemma:3.6b» B c M C h100 (by bk)
  have h102 : NC D B A := («lemma:parallelNC» D B L A (by bk)).2.2.2
  have h111 : NE B c := by
    intro h103
    have h104 : CO D B c := Or.inr (Or.inr (Or.inl h103))
    have h105 : CO D c A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D c A by bk)))))
    have h110 : CO D B A := «lemma:collinear4» c D B A (by bk) (by bk) (by bk)
    exact nc_co_false h102 h110
  have h112 : RA B c C := «lemma:ray4» B C c (Or.inr (Or.inr (h101))) h111
  have h113 : RA B C c := «lemma:ray5» B c C h112
  have h118 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h119 : EA C B A c B A := «lemma:equalangleshelper» C B A C B A c A (by bk) h113 h118
  have h120 : NC C D B := («lemma:parallelNC» C E D B (by bk)).2.1
  have h124 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h125 : EA D B C D B c := «lemma:equalangleshelper» D B C D B C D c (by bk) h124 h113
  have h126 : AS D B C C B A D B A := ⟨c, h125, h119, (show BE D c A by bk)⟩
  have h129 : EA F B A D B C := «lemma:Euclid4» F B A D B C h18 h19
  have h131 : EA F B C D B A := «lemma:angleaddition» F B A A B C F B C D B C C B A D B A (by bk) h129 (by bk) (by bk)
  have h138 : NC C B F := by
    have hf : (CO C B F) → False := by
      intro h133
      have h136 : RR C B A := «lemma:collinearright» F B A C (by bk) (by bk) (by bk)
      have h137 : ¬(RR C B A) := «lemma:8.7» B A C h2
      exact h137 h136
    exact nc_of_not_co hf
  have h141 : EA D B A C B F := «lemma:equalanglestransitive» D B A F B C C B F (by bk) (by bk)
  have h142 : EE A B B F := h3.2.1
  have h147 : EE B C D B := (show SQ B C E D by bk).2.2.1
  have h150 : (EE D A C F) ∧ (EA B D A B C F) ∧ (EA B A D B F C) := «proposition:04» B D B C A F (by bk) (by bk) h141
  have h155 : NC B A D := «lemma:equalanglesNC» B F C B A D (by bk)
  have h157 : TR A B D := (show NC A B D by bk)
  have h159 : TC A B D F B C := ⟨(show EE A B F B by bk), (show EE B D B C by bk), (show EE A D F C by bk), h157⟩
  have h160 : ET A B D F B C := «axiom:congruentequal» A B D F B C h159
  have h162 : PR B M L D := (show PG B M L D by bk).1
  have h163 : PR B D M L := (show PG B M L D by bk).2
  have h166 : PG M B D L := ⟨(show PR M B D L by bk), (show PR M L B D by bk)⟩
  have h168 : ET M B D A B D := «proposition:41» M B D L A h166 (by bk)
  have h169 : PG A B F G := «lemma:squareparallelogram» A B F G h3
  have h170 : PG B A G F := «lemma:PGflip» A B F G h169
  have h171 : CO G A C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))
  have h173 : ET A B F C B F := «proposition:41» A B F G C h169 (by bk)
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
  have h199 : BE A m F := (show MI A m F by bk).1
  have h200 : BE B m G := (show MI B m G by bk).1
  obtain ⟨n, h202⟩ := «lemma:diagonalsbisect» B M L D h181
  have h205 : BE B n L := (show MI B n L by bk).1
  have h206 : BE M n D := (show MI M n D by bk).1
  have h208 : CO M n D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h206))))
  have h210 : NC B M D := («lemma:parallelNC» B M L D h162).2.2.2
  have h212 : EF F B A G D B M L := «axiom:paste3» F A B D M B G L m n h195 h191 h200 (Or.inl (show BE F m A by bk)) h205 (Or.inl (show BE D n M by bk))
  have h213 : EF F B A G B M L D := («axiom:EFpermutation» F B A G D B M L h212).1
  have h214 : EF B M L D F B A G := «axiom:EFsymmetric» F B A G B M L D h213
  have h215 : EF B M L D A B F G := («axiom:EFpermutation» B M L D F B A G h214).2.2.2.2.2.1
  have h216 : EF A B F G B M L D := «axiom:EFsymmetric» B M L D A B F G h215
  exact ⟨M, L, (show (PG B M L D) ∧ (BE B M C) ∧ (PG M C E L) ∧ (BE D L E) ∧ (BE L M A) ∧ (RR D L A) ∧ (EF A B F G B M L D) by bk)⟩

end Euclid
