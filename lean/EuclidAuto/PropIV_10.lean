import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_rectanglerotate
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_trichotomy2
import EuclidAuto.Prop05
import EuclidAuto.Prop06
import EuclidAuto.Prop10
import EuclidAuto.Prop32
import EuclidAuto.Prop34
import EuclidAuto.PropII_11
import EuclidAuto.PropIII_02
import EuclidAuto.PropIII_32
import EuclidAuto.PropIII_37
import EuclidAuto.PropIV_1
import EuclidAuto.PropIV_5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.10» (A B : 𝕄) (h1 : NE A B) :
    ∃ X, (IS A B X) ∧ (DA A B X B A X) ∧ (DA A X B B A X) := by
  obtain ⟨C, U, V, W, Y, h2⟩ := «proposition:II.11» A B h1
  obtain ⟨J, h8⟩ := «postulate:Euclid3» A B h1
  have h10 : ON B J := ⟨A, B, A, h8, (show EE A B A B by bk), h1⟩
  obtain ⟨E, h12⟩ := «lemma:extension» B A A B (by bk) h1
  have h15 : ON E J := ⟨A, B, A, h8, (show EE A E A B by bk), h1⟩
  have h19 : LT A C A B := ⟨C, (show BE A C B by bk), (show EE A C A C by bk)⟩
  have h21 : LT A B E B := ⟨A, (show BE E A B by bk), (show EE E A A B by bk)⟩
  have h22 : LT A C E B := «lemma:lessthantransitive» A C A B E B h19 h21
  have h23 : ¬(LT E B A C) := «lemma:trichotomy2» A C E B h22
  obtain ⟨D, h24⟩ := «proposition:IV.1» J A A B E B A C h8 h15 h10 (by bk) (by bk) h23
  have h28 : EE A D A B := «axiom:circle-center-radius» J A A B D h8 (by bk)
  have h29 : NE A D := «lemma:centernotoncircle» J A A B D h8 (by bk)
  have h30 : NE B D := «axiom:nocollapse» A C B D (by bk) (by bk)
  have h36 : ¬(BE A B D) := by
    intro h31
    have h33 : LT A B A D := ⟨B, h31, (show EE A B A B by bk)⟩
    have h34 : LT A B A B := «lemma:lessthancongruence» A B A D A B h33 h28
    have h35 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h34
    exact h35 h34
  have h42 : ¬(BE A D B) := by
    intro h37
    have h39 : LT A D A B := ⟨D, h37, (show EE A D A D by bk)⟩
    have h40 : LT A B A B := «lemma:lessthancongruence2» A D A B A B h39 h28
    have h41 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h40
    exact h41 h40
  have h51 : ¬(BE B A D) := by
    intro h43
    have h45 : LT B A B D := ⟨A, h43, (show EE B A B A by bk)⟩
    have h46 : LT B A A C := «lemma:lessthancongruence» B A B D A C h45 (by bk)
    have h47 : EE B A A B := «cn:equalityreverse» B A
    have h48 : LT A B A C := «lemma:lessthancongruence2» B A A C A B h46 h47
    have h49 : LT A B A B := «lemma:lessthantransitive» A B A C A B h48 h19
    have h50 : ¬(LT A B A B) := «lemma:trichotomy2» A B A B h49
    exact h50 h49
  have h52 : NC A B D := ⟨h1, h29, h30, h36, h42, h51⟩
  have h53 : CO A B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE A C B by bk))))))
  have h55 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h56 : NC A C D := «lemma:NChelper» A B D A C h52 h55 h53 (by bk)
  obtain ⟨O, K, h57⟩ := «proposition:IV.5» A C D h56
  have h61 : NE O C := «lemma:centernotoncircle» K O O A C (by bk) (by bk)
  have h64 : NE O A := «axiom:nocollapse» O C O A h61 (by bk)
  have h66 : ON A K := ⟨O, A, O, (show CI K O O A by bk), (show EE O A O A by bk), h64⟩
  have h67 : RE B U V C := «lemma:rectanglerotate» C B U V (by bk)
  have h68 : PG C B U V := «lemma:rectangleparallelogram» C B U V (by bk)
  have h69 : (EE C V B U) ∧ (EE C B V U) ∧ (EA B C V V U B) ∧ (EA C V U U B C) ∧ (TC B C V V U B) := «proposition:34» C B U V h68
  have h73 : EF A C W Y C B U V := «axiom:EFsymmetric» C B U V A C W Y (by bk)
  have h74 : EF A C W Y B U V C := («axiom:EFpermutation» A C W Y C B U V h73).1
  have h75 : EF B U V C A C W Y := «axiom:EFsymmetric» A C W Y B U V C h74
  have h76 : TA B D K D := «proposition:III.37» K O O A A C D B B U V C A C W Y (by bk) h66 (by bk) (by bk) (by bk) h67 (by bk) (by bk) (by bk) (by bk) h75
  obtain ⟨g, h, i, j, h77⟩ := id h76
  have h81 : CO B j j := Or.inr (Or.inr (Or.inl (show j = j by bk)))
  have h83 : TA B j K D := ⟨O, O, A, j, (show CI K O O A by bk), (show ON D K by bk), (show BE B D j by bk), (show ¬(LC B j K) by bk), h81, (show NE B j by bk)⟩
  obtain ⟨M, h87⟩ := «proposition:10» D C (by bk)
  have h89 : IC M K := «proposition:III.02» K O O A D C M (by bk) (by bk) (by bk) (by bk)
  have h91 : CO D C D := Or.inr (Or.inl (show D = D by bk))
  have h92 : CO D M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D M C by bk)))))
  have h95 : NC D M A := «lemma:NChelper» D C A D M (by bk) h91 (by bk) (by bk)
  obtain ⟨q, p, h98⟩ := «postulate:line-circle» K O O A M A (by bk) h89 (by bk)
  have h101 : OS A D C p := ⟨M, (show BE A M p by bk), (show CO D C M by bk), (show NC D C A by bk)⟩
  have h103 : CO D C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h104 : OS A D C B := ⟨C, (show BE A C B by bk), h103, (show NC D C A by bk)⟩
  have h105 : OS p D C A := «lemma:oppositesidesymmetric» A D C p h101
  obtain ⟨k, h106⟩ := id h105
  have h108 : OS B D C A := «lemma:oppositesidesymmetric» A D C B h104
  obtain ⟨l, h109⟩ := id h108
  have h113 : SS p B D C := ⟨A, M, C, (show CO D C M by bk), h103, (show BE p M A by bk), (show BE B C A by bk), (show NC D C p by bk), (show NC D C B by bk)⟩
  have h114 : OS B D C j := ⟨D, (show BE B D j by bk), h91, (show NC D C B by bk)⟩
  have h115 : OS p D C j := «lemma:planeseparation» p B D C j h113 h114
  have h116 : (EA j D C D p C) ∧ (EA B D C D A C) := «proposition:III.32» K O O A B j D C p A (by bk) h83 (by bk) (by bk) (by bk) (by bk) h115 h66 h104
  have h119 : TR D A C := (show NC D A C by bk)
  have h120 : AS C D A D A C D C B := «proposition:32» D A C B h119 (by bk)
  have h121 : CO A C B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A C B by bk)))))
  have h122 : CO A C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h124 : NC B C D := «lemma:NChelper» A C D B C h56 h121 h122 (by bk)
  have h129 : AS B D C C D A B D A := ⟨C, (show EA B D C B D C by bk), (show EA C D A C D A by bk), (show BE B C A by bk)⟩
  have h130 : AS D A C C D A D C B := («lemma:anglesumcommutative» C D A D A C D C B h120).2
  have h131 : EA B D A D C B := «lemma:angleaddition» B D C C D A B D A D A C C D A D C B h129 (by bk) (by bk) h130
  have h134 : TR A B D := h52
  have h135 : IS A B D := ⟨h134, (show EE A B A D by bk)⟩
  have h136 : EA A B D A D B := «proposition:05» A B D h135
  have h138 : RA B A C := «lemma:ray4» B C A (Or.inl (show BE B C A by bk)) (by bk)
  have h142 : RA B D D := «lemma:ray4» B D D (Or.inr (Or.inl (show D = D by bk))) h30
  have h144 : EA A B D C B D := «lemma:equalangleshelper» A B D A B D C D (by bk) h138 h142
  have h150 : EA D B C A B D := «lemma:equalanglestransitive» D B C C B D A B D (by bk) (by bk)
  have h151 : EA D B C A D B := «lemma:equalanglestransitive» D B C A B D A D B h150 h136
  have h152 : EA D B C B D A := «lemma:equalanglestransitive» D B C A D B B D A h151 (by bk)
  have h153 : EA D B C D C B := «lemma:equalanglestransitive» D B C B D A D C B h152 h131
  have h154 : TR D B C := (show NC D B C by bk)
  have h155 : EE D B D C := «proposition:06» D B C h154 h153
  have h156 : EE C A A C := «cn:equalityreverse» C A
  have h157 : EE C A B D := «lemma:congruencetransitive» C A A C B D h156 (by bk)
  have h158 : EE B D D B := «cn:equalityreverse» B D
  have h159 : EE C A D B := «lemma:congruencetransitive» C A B D D B h157 h158
  have h160 : EE C A D C := «lemma:congruencetransitive» C A D B D C h159 h155
  have h163 : TR C A D := (show NC C A D by bk)
  have h164 : IS C A D := ⟨h163, (show EE C A C D by bk)⟩
  have h165 : EA C A D C D A := «proposition:05» C A D h164
  have h167 : EA D A C C D A := «lemma:equalanglestransitive» D A C C A D C D A (by bk) h165
  have h168 : DA D C B D A C := «lemma:sumofequalsisdouble» D A C C D A D C B h167 h130
  have h169 : AS D A C D A C D C B := «lemma:doublesum2» D C B D A C h168
  have h171 : RA A B C := «lemma:ray4» A C B (Or.inl (show BE A C B by bk)) h1
  have h173 : RA A D D := «lemma:ray4» A D D (Or.inr (Or.inl (show D = D by bk))) h29
  have h176 : EA B A D C A D := «lemma:equalangleshelper» B A D B A D C D (by bk) h171 h173
  have h178 : EA D A C B A D := «lemma:equalanglestransitive» D A C C A D B A D (by bk) (by bk)
  have h179 : AS B A D B A D D C B := «lemma:anglesumrespectscongruence» D A C D A C D C B B A D B A D h169 h178 h178
  have h184 : EA D C B A D B := «lemma:equalanglestransitive» D C B B D A A D B (by bk) (by bk)
  have h185 : EA D C B A B D := «lemma:equalanglestransitive» D C B A D B A B D h184 (by bk)
  have h186 : AS B A D B A D A B D := «lemma:angleaddition2» B A D B A D D C B A B D h179 h185
  have h187 : DA A B D B A D := «lemma:doublesum» B A D A B D h186
  have h188 : AS B A D B A D A D B := «lemma:angleaddition2» B A D B A D A B D A D B h186 h136
  have h189 : DA A D B B A D := «lemma:doublesum» B A D A D B h188
  exact ⟨D, (show (IS A B D) ∧ (DA A B D B A D) ∧ (DA A D B B A D) by bk)⟩

end Euclid
