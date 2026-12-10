import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_crossbar4
import EuclidAuto.L_doublesum
import EuclidAuto.L_doublesum2
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extensionunique
import EuclidAuto.L_localextension
import EuclidAuto.L_ray4
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.Prop05
import EuclidAuto.Prop32
import EuclidAuto.PropIII_20A
import EuclidAuto.PropIII_20C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20» (E D C B K M U V : 𝕄) (h1 : EE E D E C) (h2 : EE E D E B) (h3 : NC D B C) (h4 : NC E D B) (h5 : NC E D C) (h6 : EE E K E M) (h7 : BE K E M) (h8 : BE D U B) (h9 : BE D V C) (h10 : CO K M U) (h11 : CO K M V) :
    DA B E C B D C := by
  have h13 : EE E C E B := «lemma:congruencetransitive» E C E D E B (by bk) h2
  have h15 : EE E B E D := «lemma:congruencetransitive» E B E C E D (by bk) (by bk)
  obtain ⟨G, h18⟩ := «lemma:localextension» D E D (by bk) (by bk)
  have h21 : CO D B U := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h8)))))
  have h22 : CO D C V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h9)))))
  have h24 : CO D B D := Or.inr (Or.inl (show D = D by bk))
  have h28 : NC U D C := «lemma:NChelper» D B C U D h3 h21 h24 (by bk)
  have h33 : CO C D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
  have h36 : NC D V U := «lemma:NChelper» C D U D V (by bk) h33 (by bk) (by bk)
  have h39 : CO K E M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h43 : CO M E U := «lemma:collinear4» K M E U (by bk) (by bk) (by bk)
  have h45 : CO M E V := «lemma:collinear4» K M E V (by bk) (by bk) (by bk)
  have h48 : CO E U V := «lemma:collinear4» M E U V h43 h45 (by bk)
  have h50 : (U = V) ∨ (U = E) ∨ (V = E) ∨ (BE V U E) ∨ (BE U V E) ∨ (BE U E V) := (show CO U V E by bk)
  have h189 : DA B E C B D C := by
    rcases h50 with h52 | h57 | h96 | h135 | h138 | h153
    · have h55 : DA B E C B D C := by
        have hf : (¬(DA B E C B D C)) → False := by
          intro h53
          exact (show NE U V by bk) h52
        exact Classical.byContradiction hf
      exact h55
    · have h59 : TR C D E := (show NC C D E by bk)
      have h61 : AS E C D C D E C E G := «proposition:32» C D E G h59 (by bk)
      have h63 : TR E D C := h5
      have h64 : IS E D C := ⟨h63, (show EE E D E C by bk)⟩
      have h65 : EA E D C E C D := «proposition:05» E D C h64
      have h66 : EA C D E D C E := «lemma:equalanglesflip» E D C E C D h65
      have h70 : AS E D C E D C C E G := «lemma:anglesumrespectscongruence» E C D C D E C E G E D C E D C h61 (by bk) (by bk)
      have h71 : BE D U G := by have hr := (show BE D E G by bk); subst h57; exact hr
      have h74 : EE E G E B := «lemma:congruencetransitive» E G E D E B (by bk) (by bk)
      have h76 : BE D E B := by subst h57; exact h8
      have h77 : G = B := «lemma:extensionunique» D E G B (by bk) h76 h74
      have h79 : AS E D C E D C C E B := by subst h77; exact h70
      have h80 : NC C E B := «lemma:anglesumNC» E D C E D C C E B h79
      have h82 : AS E D C E D C B E C := «lemma:angleaddition2» E D C E D C C E B B E C h79 (by bk)
      have h85 : RA D E B := «lemma:ray4» D B E (Or.inr (Or.inr (h76))) (by bk)
      have h87 : RA D C C := «lemma:ray4» D C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
      have h90 : EA E D C B D C := «lemma:equalangleshelper» E D C E D C B C (by bk) h85 h87
      have h91 : AS B D C B D C B E C := «lemma:anglesumrespectscongruence» E D C E D C B E C B D C B D C h82 h90 h90
      have h94 : DA B E C B D C := «lemma:sumofequalsisdouble» B D C B D C B E C (by bk) h91
      exact h94
    · have h98 : TR B D E := (show NC B D E by bk)
      have h100 : AS E B D B D E B E G := «proposition:32» B D E G h98 (by bk)
      have h102 : TR E D B := h4
      have h103 : IS E D B := ⟨h102, (show EE E D E B by bk)⟩
      have h104 : EA E D B E B D := «proposition:05» E D B h103
      have h105 : EA B D E D B E := «lemma:equalanglesflip» E D B E B D h104
      have h109 : AS E D B E D B B E G := «lemma:anglesumrespectscongruence» E B D B D E B E G E D B E D B h100 (by bk) (by bk)
      have h110 : BE D V G := by have hr := (show BE D E G by bk); subst h96; exact hr
      have h113 : EE E G E C := «lemma:congruencetransitive» E G E D E C (by bk) (by bk)
      have h115 : BE D E C := by subst h96; exact h9
      have h116 : G = C := «lemma:extensionunique» D E G C (by bk) h115 h113
      have h118 : AS E D B E D B B E C := by subst h116; exact h109
      have h121 : RA D E C := «lemma:ray4» D C E (Or.inr (Or.inr (h115))) (by bk)
      have h123 : RA D B B := «lemma:ray4» D B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
      have h126 : EA E D B C D B := «lemma:equalangleshelper» E D B E D B C B (by bk) h121 h123
      have h129 : EA E D B B D C := «lemma:equalanglestransitive» E D B C D B B D C h126 (by bk)
      have h130 : AS B D C B D C B E C := «lemma:anglesumrespectscongruence» E D B E D B B E C B D C B D C h118 h129 h129
      have h133 : DA B E C B D C := «lemma:sumofequalsisdouble» B D C B D C B E C (by bk) h130
      exact h133
    · have h136 : DA B E C B D C := «proposition:III.20C» E D C B K M U V h1 h2 h3 h4 h5 h6 h7 h8 h9 (by bk) (by bk) h135
      exact h136
    · have h141 : DA C E B C D B := «proposition:III.20C» E D B C K M V U h2 h1 (by bk) h5 h4 h6 h7 h9 h8 (by bk) (by bk) h138
      have h142 : AS C D B C D B C E B := «lemma:doublesum2» C E B C D B h141
      have h143 : NC C E B := «lemma:anglesumNC» C D B C D B C E B h142
      have h147 : EA B E C C E B := «lemma:equalanglesflip» C E B B E C (by bk)
      have h149 : AS B D C B D C C E B := «lemma:anglesumrespectscongruence» C D B C D B C E B B D C B D C h142 (by bk) (by bk)
      have h150 : AS B D C B D C B E C := «lemma:angleaddition2» B D C B D C C E B B E C h149 (by bk)
      have h151 : DA B E C B D C := «lemma:doublesum» B D C B E C h150
      exact h151
    · have h156 : CO D U B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h159 : CO B D D := Or.inr (Or.inr (Or.inl (show D = D by bk)))
      have h161 : NC U D C := «lemma:NChelper» B D C U D (by bk) (by bk) h159 (by bk)
      have h163 : CO D C D := Or.inr (Or.inl (show D = D by bk))
      have h164 : CO D V C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
      have h166 : NC D V U := «lemma:NChelper» D C U D V (by bk) h163 (by bk) (by bk)
      have h168 : TR U D V := (show NC U D V by bk)
      obtain ⟨H, h173⟩ := «lemma:crossbar4» B D C U V E (by bk) (by bk) (by bk) (by bk)
      have h187 : DA B E C B D C := «proposition:III.20A» D E C B H (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
      exact h187
  exact h189

end Euclid
