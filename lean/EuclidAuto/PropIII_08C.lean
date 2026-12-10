import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_3_6c
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_insideoutside
import EuclidAuto.L_lessthanbetween2
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_outerconnectivity
import EuclidAuto.L_outsidecircle
import EuclidAuto.L_outsidesecant
import EuclidAuto.L_partnotequalwhole
import EuclidAuto.L_trichotomy2
import EuclidAuto.PropIII_08B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08C» (J M A D G K L k l W U V : 𝕄) (h1 : CI J M M A) (h2 : OC D J) (h3 : BE D G M) (h4 : EE M A M G) (h5 : EE M A M K) (h6 : EE M A M L) (h7 : EE M A M k) (h8 : EE M A M l) (h9 : BE D K k) (h10 : BE D L l) (h11 : EE D K D L) (h12 : BE W U K) (h13 : BE W V L) (h14 : BE D U V) (h15 : BE D V M) (h16 : NC D M K) (h17 : NC D M L) (h18 : BE M V G) :
    K = L := by
  have h204 : K = L := by
    have hf : (NE K L) → False := by
      intro h23
      have h29 : BE D U M := «lemma:3.6b» D U V M h14 h15
      have h31 : BE M V U := «lemma:3.6c» M V D U (by bk) (by bk)
      have h37 : NE M A := «axiom:nocollapse» M G M A (by bk) (by bk)
      have h74 : NC W K M := by
        have hf : (CO W K M) → False := by
          intro h43
          have h45 : CO W U K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
          have h49 : CO K U M := «lemma:collinear4» W K U M (by bk) h43 (by bk)
          have h52 : CO D U V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
          have h53 : CO D V M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
          have h56 : CO V U M := «lemma:collinear4» D V U M (by bk) h53 (by bk)
          have h63 : CO M K V := «lemma:collinear4» U M K V (by bk) (by bk) (by bk)
          have h72 : CO M K D := «lemma:collinear4» V M K D (by bk) (by bk) (by bk)
          exact nc_co_false h16 (show CO D M K by bk)
        exact nc_of_not_co hf
      obtain ⟨P, h80⟩ := «postulate:Pasch-outer» M V U W K h31 h12 h74
      have h86 : LT M P M K := ⟨P, (show BE M P K by bk), (show EE M P M P by bk)⟩
      have h88 : LT M P M A := «lemma:lessthancongruence» M P M K M A h86 (by bk)
      have h105 : NE P L := by
        intro h92
        have h95 : EE M P M L := by have hr := (show EE M P M P by bk); subst h92; exact hr
        have h96 : EE M P M A := «lemma:congruencetransitive» M P M L M A h95 (by bk)
        obtain ⟨x, h99⟩ := id h88
        have h102 : EE M x M A := «lemma:congruencetransitive» M x M P M A (by bk) h96
        have h104 : ¬(EE M x M A) := «lemma:partnotequalwhole» M x A (by bk)
        exact h104 h102
      have h107 : ON L J := ⟨M, A, M, h1, (show EE M L M A by bk), h37⟩
      have h124 : ¬(BE V L P) := by
        intro h108
        have h111 : LT M V M G := ⟨V, h18, (show EE M V M V by bk)⟩
        have h112 : LT M V M A := «lemma:lessthancongruence» M V M G M A h111 (by bk)
        have h114 : IC V J := ⟨M, M, A, h1, Or.inr (h112)⟩
        have h117 : OC P J := «lemma:insideoutside» J M M A V L P h1 h37 h114 h107 h108
        have h120 : LT M A M P := «lemma:outsidecircle» J M M A P h1 h37 h117
        have h123 : ¬(LT M A M P) := «lemma:trichotomy2» M P M A h88
        exact h123 h120
      have h127 : BE V P L := by
        have hf : (¬(BE V P L)) → False := by
          intro h125
          have h126 : P = L := «lemma:outerconnectivity» W V P L (by bk) h13 h125 h124
          exact h105 h126
        exact Classical.byContradiction hf
      obtain ⟨Q, h138⟩ := «postulate:Pasch-outer» L P V M D (by bk) (by bk) (by bk)
      have h148 : ON l J := ⟨M, A, M, h1, (show EE M l M A by bk), h37⟩
      have h155 : CO D Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D Q L by bk)))))
      have h156 : CO D L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
      have h158 : CO L Q l := «lemma:collinear4» D L Q l (by bk) h156 (by bk)
      have h160 : BE Q L l := «lemma:3.6a» D Q L l (by bk) h10
      have h166 : ¬(BE L Q l) := by
        intro h163
        have h164 : BE Q L Q := «axiom:innertransitivity» Q L l Q h160 h163
        have h165 : ¬(BE Q L Q) := «axiom:betweennessidentity» Q L
        exact h165 h164
      have h169 : LT M A M Q := «lemma:outsidesecant» J M M A L l Q h1 h37 h107 h148 (by bk) (by bk) (by bk) (by bk) h166
      have h170 : LT M K M Q := «lemma:lessthancongruence2» M A M Q M K h169 h5
      have h171 : BE M K Q := «lemma:lessthanbetween2» M K Q P h170 (by bk) (by bk)
      obtain ⟨S, h178⟩ := «postulate:Pasch-outer» M K Q D L h171 (by bk) (by bk)
      have h193 : NC D S L := by
        have hf : (CO D S L) → False := by
          intro h187
          have h188 : CO M S L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE M S L by bk)))))
          have h191 : CO L D M := «lemma:collinear4» S L D M (by bk) (by bk) (by bk)
          exact nc_co_false h17 (show CO D M L by bk)
        exact nc_of_not_co hf
      have h196 : (LT D G D K) ∧ (LT D K D L) := «proposition:III.08B» J M A D G K L S h1 h2 h3 h4 h5 h6 (by bk) (by bk) h193
      have h201 : LT D K D K := «lemma:lessthancongruence» D K D L D K (by bk) (by bk)
      have h202 : ¬(LT D K D K) := «lemma:trichotomy2» D K D K h201
      exact h202 h201
    exact Classical.byContradiction hf
  exact h204

end Euclid
