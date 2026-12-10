import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_7a
import EuclidAuto.L_8_2
import EuclidAuto.L_9_5
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGflip
import EuclidAuto.L_PGsymmetric
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_equaltorightisright
import EuclidAuto.L_extension
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray2
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_triangletoparallelogram
import EuclidAuto.Prop11B
import EuclidAuto.Prop31short
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:46» (A B R : 𝕄) (h1 : NE A B) (h2 : NC A B R) :
    ∃ X Y, (SQ A B X Y) ∧ (OS Y A B R) ∧ (PG A B X Y) := by
  obtain ⟨F, h4⟩ := «lemma:extension» B A A B (by bk) h1
  have h7 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A F by bk)))))
  have h9 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h11 : NC B F R := «lemma:NChelper» B A R B F (by bk) h9 h7 (by bk)
  obtain ⟨C, h12⟩ := «proposition:11B» B A F R (by bk) h11
  obtain ⟨v1_X, h14'⟩ := (show OS C B F R by bk)
  have h14 : NC B F C := h14'.2.2
  have h16 : CO B F B := Or.inr (Or.inl (show B = B by bk))
  have h17 : NC B A C := «lemma:NChelper» B F C B A h14 h16 (by bk) (by bk)
  obtain ⟨D, h19⟩ := «lemma:layoff» A C A B (by bk) h1
  have h21 : RA A D C := «lemma:ray5» A C D (by bk)
  have h23 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  obtain ⟨q, h24⟩ := (show OS C B F R by bk)
  have h31 : NC A B C := «lemma:NChelper» B F C A B (by bk) (by bk) h16 h1
  have h36 : CO B A q := «lemma:collinear4» F B A q (by bk) (by bk) (by bk)
  have h38 : OS C A B R := ⟨q, (show BE C q R by bk), (show CO A B q by bk), h31⟩
  have h39 : OS D A B R := «lemma:9.5» C A B R A D h38 h21 h23
  have h42 : CO C A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h43 : CO A C D := «lemma:rayimpliescollinear» A C D (by bk)
  have h45 : NE A D := «lemma:ray2» A D C h21
  have h48 : NC A D B := «lemma:NChelper» C A B A D (by bk) h42 (by bk) h45
  have h52 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h54 : NC F B D := «lemma:NChelper» A B D F B (by bk) (by bk) h52 (by bk)
  obtain ⟨G, e, M, h55⟩ := «proposition:31short» F A B D (by bk) h54
  have h60 : PR G e A B := «lemma:collinearparallel» G e F B A (by bk) (by bk) (by bk)
  have h62 : CO G D e := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G D e by bk)))))
  obtain ⟨E, h64⟩ := «lemma:triangletoparallelogram» A B G e D (by bk) (by bk)
  have h67 : RR C A B := «lemma:8.2» B A C (by bk)
  have h70 : RR D A B := «lemma:collinearright» C A B D h67 (by bk) (by bk)
  have h71 : RR B A D := «lemma:8.2» D A B h70
  have h73 : RR G D A := «lemma:equaltorightisright» D A B G D A h70 (by bk)
  obtain ⟨p, h74⟩ := id h73
  have h82 : RR p D A := ⟨G, (show BE p D G by bk), (show EE p D G D by bk), (show EE p A G A by bk), (show NE D A by bk)⟩
  have h84 : PR D A E B := (show PG D E B A by bk).2
  have h85 : TP D A E B := «lemma:paralleldef2B» D A E B h84
  have h86 : SS E B D A := h85.2.2.2
  have h88 : CO D A D := Or.inr (Or.inl (show D = D by bk))
  have h91 : CO D M A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D M A by bk)))))
  have h93 : OS B D A G := ⟨M, (show BE B M G by bk), (show CO D A M by bk), (show NC D A B by bk)⟩
  have h94 : OS E D A G := «lemma:planeseparation» E B D A G h86 h93
  obtain ⟨v2_X, h95'⟩ := id h94
  have h95 : NC D A E := h95'.2.2
  have h96 : OS G D A E := «lemma:oppositesidesymmetric» E D A G h94
  obtain ⟨v3_X, h97'⟩ := id h96
  have h97 : NC D A G := h97'.2.2
  obtain ⟨d, h98⟩ := id h94
  have h108 : ¬(SS E G D A) := by
    intro h106
    have h107 : ¬(OS E D A G) := «lemma:samenotopposite» E G D A h106
    exact h107 h94
  have h115 : ¬(BE D G E) := by
    intro h109
    have h113 : BE E D e := «lemma:3.7a» E G D e (by bk) (by bk)
    have h114 : SS E G D A := ⟨e, D, D, (show CO D A D by bk), (show CO D A D by bk), h113, (show BE G D e by bk), (show NC D A E by bk), h97⟩
    exact h108 h114
  have h120 : ¬(BE G E D) := by
    intro h116
    have h118 : BE E D e := «lemma:3.6a» G E D e h116 (by bk)
    have h119 : SS E G D A := ⟨e, D, D, h88, h88, h118, (show BE G D e by bk), (show NC D A E by bk), h97⟩
    exact h108 h119
  have h123 : NC G e F := («lemma:parallelNC» G e F B (by bk)).1
  have h126 : CO G D E := «lemma:collinear4» e G D E (by bk) (by bk) (by bk)
  have h127 : (G = D) ∨ (G = E) ∨ (D = E) ∨ (BE D G E) ∨ (BE G D E) ∨ (BE G E D) := h126
  have h156 : BE G D E := by
    rcases h127 with h129 | h134 | h139 | h144 | h149 | h151
    · have h132 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h130
          exact (show NE G D by bk) h129
        exact Classical.byContradiction hf
      exact h132
    · have h137 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h135
          exact (show NE G E by bk) h134
        exact Classical.byContradiction hf
      exact h137
    · have h142 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h140
          exact (show NE D E by bk) h139
        exact Classical.byContradiction hf
      exact h142
    · have h147 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h145
          exact (show ¬(BE D G E) by bk) h144
        exact Classical.byContradiction hf
      exact h147
    · exact h149
    · have h154 : BE G D E := by
        have hf : (¬(BE G D E)) → False := by
          intro h152
          exact (show ¬(BE G E D) by bk) h151
        exact Classical.byContradiction hf
      exact h154
  have h157 : CO G D E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h156))))
  have h159 : RR E D A := «lemma:collinearright» G D A E h73 h157 (by bk)
  have h161 : (EE D A E B) ∧ (EE D E A B) ∧ (EA E D A A B E) ∧ (EA D A B B E D) ∧ (TC E D A A B E) := «proposition:34» D E B A (by bk)
  have h171 : EE A B E B := «lemma:congruencetransitive» A B A D E B (by bk) (by bk)
  have h178 : RR B E D := «lemma:equaltorightisright» D A B B E D (by bk) (by bk)
  have h179 : RR A B E := «lemma:equaltorightisright» E D A A B E (by bk) (by bk)
  have h181 : SQ A B E D := ⟨(show EE A B E D by bk), (show EE A B B E by bk), (show EE A B D A by bk), (show RR D A B by bk), h179, h178, (show RR E D A by bk)⟩
  have h182 : PG B A D E := «lemma:PGsymmetric» D E B A (by bk)
  have h183 : PG A B E D := «lemma:PGflip» B A D E h182
  exact ⟨E, D, (show (SQ A B E D) ∧ (OS D A B R) ∧ (PG A B E D) by bk)⟩

end Euclid
