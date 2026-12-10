import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_3_6c
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_insideoutside
import EuclidLean.L_lessthanbetween2
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_outerconnectivity
import EuclidLean.L_outsidecircle
import EuclidLean.L_outsidesecant
import EuclidLean.L_partnotequalwhole
import EuclidLean.L_trichotomy2
import EuclidLean.PropIII_08B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08C» (J M A D G K L k l W U V : 𝕄) (h1 : CI J M M A) (h2 : OC D J) (h3 : BE D G M) (h4 : EE M A M G) (h5 : EE M A M K) (h6 : EE M A M L) (h7 : EE M A M k) (h8 : EE M A M l) (h9 : BE D K k) (h10 : BE D L l) (h11 : EE D K D L) (h12 : BE W U K) (h13 : BE W V L) (h14 : BE D U V) (h15 : BE D V M) (h16 : NC D M K) (h17 : NC D M L) (h18 : BE M V G) :
    K = L := by
  have h204 : K = L := by
    have hf : (NE K L) → False := by
      intro h23
      have h27 : BE V U D := «axiom:betweennesssymmetry» D U V h14
      have h28 : BE M V D := «axiom:betweennesssymmetry» D V M h15
      have h29 : BE D U M := «lemma:3.6b» D U V M h14 h15
      have h30 : BE M U D := «axiom:betweennesssymmetry» D U M h29
      have h31 : BE M V U := «lemma:3.6c» M V D U h28 h27
      have h32 : BE U V M := «axiom:betweennesssymmetry» M V U h31
      have h33 : BE K U W := «axiom:betweennesssymmetry» W U K h12
      have h34 : BE L V W := «axiom:betweennesssymmetry» W V L h13
      have h35 : NE M G := («lemma:betweennotequal» M V G h18).2.2
      have h36 : EE M G M A := «lemma:congruencesymmetric» M A M G h4
      have h37 : NE M A := «axiom:nocollapse» M G M A h35 h36
      have h74 : NC W K M := by
        have hf : (CO W K M) → False := by
          intro h43
          have h44 : NE M U := («lemma:betweennotequal» M U D h30).2.1
          have h45 : CO W U K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
          have h46 : NE W K := («lemma:betweennotequal» W U K h12).2.2
          have h47 : CO W M K := («lemma:collinearorder» W K M h43).2.2.2.1
          have h48 : CO W K U := («lemma:collinearorder» W U K h45).2.2.2.1
          have h49 : CO K U M := «lemma:collinear4» W K U M h48 h43 h46
          have h50 : NE K U := («lemma:betweennotequal» K U W h33).2.1
          have h52 : CO D U V := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
          have h53 : CO D V M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
          have h54 : NE D V := («lemma:betweennotequal» D V M h15).2.1
          have h55 : CO D V U := («lemma:collinearorder» D U V h52).2.2.2.1
          have h56 : CO V U M := «lemma:collinear4» D V U M h55 h53 h54
          have h57 : NE V U := («lemma:betweennotequal» M V U h31).1
          have h58 : CO U M K := («lemma:collinearorder» K U M h49).2.1
          have h61 : CO U M V := («lemma:collinearorder» V U M h56).2.1
          have h62 : NE U M := «lemma:inequalitysymmetric» M U h44
          have h63 : CO M K V := «lemma:collinear4» U M K V h58 h61 h62
          have h66 : CO V M K := («lemma:collinearorder» M K V h63).2.2.1
          have h67 : CO D M V := («lemma:collinearorder» D V M h53).2.2.2.1
          have h68 : NE V M := («lemma:betweennotequal» U V M h32).1
          have h71 : CO V M D := («lemma:collinearorder» D V M h53).2.1
          have h72 : CO M K D := «lemma:collinear4» V M K D h66 h71 h68
          have h73 : CO D M K := («lemma:collinearorder» M K D h72).2.2.1
          exact nc_co_false h16 h73
        exact nc_of_not_co hf
      obtain ⟨P, h80⟩ := «postulate:Pasch-outer» M V U W K h31 h12 h74
      have h81 : BE M P K := h80.1
      have h82 : BE W V P := h80.2
      have h85 : EE M P M P := «cn:congruencereflexive» M P
      have h86 : LT M P M K := ⟨P, h81, h85⟩
      have h87 : EE M K M A := «lemma:congruencesymmetric» M A M K h5
      have h88 : LT M P M A := «lemma:lessthancongruence» M P M K M A h86 h87
      have h105 : NE P L := by
        intro h92
        have h93 : EE M A M L := h6
        have h94 : EE M L M A := «lemma:congruencesymmetric» M A M L h93
        have h95 : EE M P M L := by subst h92; exact h85
        have h96 : EE M P M A := «lemma:congruencetransitive» M P M L M A h95 h94
        obtain ⟨x, h99⟩ := id h88
        have h100 : BE M x A := h99.1
        have h101 : EE M x M P := h99.2
        have h102 : EE M x M A := «lemma:congruencetransitive» M x M P M A h101 h96
        have h103 : NE M A := h37
        have h104 : ¬(EE M x M A) := «lemma:partnotequalwhole» M x A h100
        exact h104 h102
      have h106 : EE M L M A := «lemma:congruencesymmetric» M A M L h6
      have h107 : ON L J := ⟨M, A, M, h1, h106, h37⟩
      have h124 : ¬(BE V L P) := by
        intro h108
        have h110 : EE M V M V := «cn:congruencereflexive» M V
        have h111 : LT M V M G := ⟨V, h18, h110⟩
        have h112 : LT M V M A := «lemma:lessthancongruence» M V M G M A h111 h36
        have h113 : (V = M) ∨ (LT M V M A) := Or.inr (h112)
        have h114 : IC V J := ⟨M, M, A, h1, Or.inr (h112)⟩
        have h117 : OC P J := «lemma:insideoutside» J M M A V L P h1 h37 h114 h107 h108
        have h120 : LT M A M P := «lemma:outsidecircle» J M M A P h1 h37 h117
        have h123 : ¬(LT M A M P) := «lemma:trichotomy2» M P M A h88
        exact h123 h120
      have h127 : BE V P L := by
        have hf : (¬(BE V P L)) → False := by
          intro h125
          have h126 : P = L := «lemma:outerconnectivity» W V P L h82 h13 h125 h124
          exact h105 h126
        exact Classical.byContradiction hf
      have h128 : BE L P V := «axiom:betweennesssymmetry» V P L h127
      have h135 : BE M V D := «axiom:betweennesssymmetry» D V M h15
      have h136 : NC M D L := («lemma:NCorder» D M L h17).1
      obtain ⟨Q, h138⟩ := «postulate:Pasch-outer» L P V M D h128 h135 h136
      have h139 : BE L Q D := h138.1
      have h140 : BE M P Q := h138.2
      have h142 : BE D Q L := «axiom:betweennesssymmetry» L Q D h139
      have h147 : EE M l M A := «lemma:congruencesymmetric» M A M l h8
      have h148 : ON l J := ⟨M, A, M, h1, h147, h37⟩
      have h150 : NE D L := («lemma:betweennotequal» D L l h10).2.1
      have h151 : NE L l := («lemma:betweennotequal» D L l h10).1
      have h152 : NE Q L := («lemma:betweennotequal» D Q L h142).1
      have h155 : CO D Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h142))))
      have h156 : CO D L l := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
      have h157 : CO D L Q := («lemma:collinearorder» D Q L h155).2.2.2.1
      have h158 : CO L Q l := «lemma:collinear4» D L Q l h157 h156 h150
      have h160 : BE Q L l := «lemma:3.6a» D Q L l h142 h10
      have h161 : NE Q l := («lemma:betweennotequal» Q L l h160).2.2
      have h166 : ¬(BE L Q l) := by
        intro h163
        have h164 : BE Q L Q := «axiom:innertransitivity» Q L l Q h160 h163
        have h165 : ¬(BE Q L Q) := «axiom:betweennessidentity» Q L
        exact h165 h164
      have h168 : CO L l Q := («lemma:collinearorder» L Q l h158).2.2.2.1
      have h169 : LT M A M Q := «lemma:outsidesecant» J M M A L l Q h1 h37 h107 h148 h151 h168 h152 h161 h166
      have h170 : LT M K M Q := «lemma:lessthancongruence2» M A M Q M K h169 h5
      have h171 : BE M K Q := «lemma:lessthanbetween2» M K Q P h170 h81 h140
      have h176 : NC D L M := («lemma:NCorder» M D L h136).2.1
      obtain ⟨S, h178⟩ := «postulate:Pasch-outer» M K Q D L h171 h142 h176
      have h179 : BE M S L := h178.1
      have h180 : BE D K S := h178.2
      have h185 : NE S L := («lemma:betweennotequal» M S L h179).1
      have h193 : NC D S L := by
        have hf : (CO D S L) → False := by
          intro h187
          have h188 : CO M S L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h179))))
          have h189 : CO S L D := («lemma:collinearorder» D S L h187).2.1
          have h190 : CO S L M := («lemma:collinearorder» M S L h188).2.1
          have h191 : CO L D M := «lemma:collinear4» S L D M h189 h190 h185
          have h192 : CO D M L := («lemma:collinearorder» L D M h191).2.1
          exact nc_co_false h17 h192
        exact nc_of_not_co hf
      have h196 : (LT D G D K) ∧ (LT D K D L) := «proposition:III.08B» J M A D G K L S h1 h2 h3 h4 h5 h6 h180 h179 h193
      have h197 : LT D K D L := h196.2
      have h200 : EE D L D K := «lemma:congruencesymmetric» D K D L h11
      have h201 : LT D K D K := «lemma:lessthancongruence» D K D L D K h197 h200
      have h202 : ¬(LT D K D K) := «lemma:trichotomy2» D K D K h201
      exact h202 h201
    exact Classical.byContradiction hf
  exact h204

end Euclid
