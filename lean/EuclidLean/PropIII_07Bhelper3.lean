import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_crossflip
import EuclidLean.L_crosssymmetric
import EuclidLean.L_droppedperpendicularunique
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_extensionunique
import EuclidLean.L_fiveline
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oncircle
import EuclidLean.PropIII_07B_NC
import EuclidLean.PropIII_07Bhelper

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.07Bhelper3» (J E D G H K A F : 𝕄) (h1 : CI J E E D) (h2 : NE E G) (h3 : ON G J) (h4 : ON H J) (h5 : ON K J) (h6 : NE G H) (h7 : BE A E D) (h8 : ON A J) (h9 : ON D J) (h10 : BE E F D) (h11 : EE F G F H) (h12 : EE F K F H) (h13 : NC A D G) (h14 : NC A D H) (h15 : NE K H) :
    K = G := by
  have h16 : NC A D K := «proposition:III.07B-NC» J E D K H A F h1 h5 h4 h15 h7 h8 h9 h10 h12 h14
  have h17 : NE K A := («lemma:NCdistinct» A D K h16).2.2.2.2.2
  have h18 : NE K D := («lemma:NCdistinct» A D K h16).2.2.2.2.1
  have h19 : BE A E F := «axiom:innertransitivity» A E D F h7 h10
  have h20 : NE E D := («lemma:betweennotequal» A E D h7).1
  have h21 : NC A H D := («lemma:NCorder» A D H h14).2.2.2.1
  have h22 : NC A G D := («lemma:NCorder» A D G h13).2.2.2.1
  have h23 : NE E H := «lemma:centernotoncircle» J E E D H h1 h4
  have h24 : NE H G := «lemma:inequalitysymmetric» G H h6
  have h25 : ¬(CR A G H D) := «proposition:III.07Bhelper» J E D A F G H h1 h7 h19 h3 h4 h8 h6 h11 h21
  have h28 : ¬(CR G A H D) := by
    intro h26
    have h27 : CR A G H D := («lemma:crossflip» G A H D h26).1
    exact h25 h27
  have h29 : EE F H F G := «lemma:congruencesymmetric» F G F H h11
  have h30 : ¬(CR A H G D) := «proposition:III.07Bhelper» J E D A F H G h1 h7 h19 h4 h3 h8 h24 h29 h22
  have h33 : ¬(CR G D A H) := by
    intro h31
    have h32 : CR A H G D := «lemma:crosssymmetric» G D A H h31
    exact h30 h32
  have h223 : K = G := by
    have hf : (NE K G) → False := by
      intro h34
      have h35 : ¬(CR A K H D) := «proposition:III.07Bhelper» J E D A F K H h1 h7 h19 h5 h4 h8 h15 h12 h21
      have h36 : EE E G E D := «lemma:oncircle» J E E D G h1 h20 h3
      have h37 : EE E A E D := «lemma:oncircle» J E E D A h1 h20 h8
      have h38 : EE E D E A := «lemma:congruencesymmetric» E A E D h37
      have h39 : EE E H E D := «lemma:oncircle» J E E D H h1 h20 h4
      have h40 : EE E D E H := «lemma:congruencesymmetric» E H E D h39
      have h41 : EE E G E H := «lemma:congruencetransitive» E G E D E H h36 h40
      have h42 : NE G A := («lemma:NCdistinct» A G D h22).2.2.2.1
      have h43 : NE G H := h6
      have h44 : NE G D := («lemma:NCdistinct» A G D h22).2.1
      have h45 : NE A H := («lemma:NCdistinct» A H D h21).1
      have h46 : NE A D := («lemma:NCdistinct» A D K h16).1
      have h47 : NE H D := («lemma:NCdistinct» A H D h21).2.1
      have h48 : NE E G := «lemma:centernotoncircle» J E E D G h1 h3
      have h49 : EE E G E A := «lemma:congruencetransitive» E G E D E A h36 h38
      have h50 : CR G H A D := «postulate:cyclicquad» E G A H D h49 h41 h36 h42 h43 h44 h45 h46 h47 h48 h33 h28
      obtain ⟨Q, h52⟩ := id h50
      have h53 : BE G Q H := h52.1
      have h54 : BE A Q D := h52.2
      have h55 : CO A Q D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
      have h56 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h57 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
      have h58 : NE A E := («lemma:betweennotequal» A E F h19).2.1
      have h59 : CO E F D := «lemma:collinear4» A E F D h57 h56 h58
      have h60 : CO D F E := («lemma:collinearorder» E F D h59).2.2.2.2
      have h61 : CO D Q A := («lemma:collinearorder» A Q D h55).2.2.2.2
      have h62 : CO A D Q := («lemma:collinearorder» D Q A h61).2.2.1
      have h63 : CO A D E := («lemma:collinearorder» A E D h56).2.2.2.1
      have h64 : NE A D := («lemma:betweennotequal» A Q D h54).2.2
      have h65 : CO D Q E := «lemma:collinear4» A D Q E h62 h63 h64
      have h66 : CO E D Q := («lemma:collinearorder» D Q E h65).2.2.1
      have h67 : CO E D F := («lemma:collinearorder» D F E h60).2.2.1
      have h68 : NE E D := («lemma:betweennotequal» A E D h7).1
      have h69 : CO D Q F := «lemma:collinear4» E D Q F h66 h67 h68
      have h70 : CO D E Q := («lemma:collinearorder» E D Q h66).1
      have h71 : CO D E F := («lemma:collinearorder» E D F h67).1
      have h72 : NE D E := «lemma:inequalitysymmetric» E D h68
      have h73 : CO E Q F := «lemma:collinear4» D E Q F h70 h71 h72
      have h74 : EE E Q E Q := «cn:congruencereflexive» E Q
      have h75 : EE Q F Q F := «cn:congruencereflexive» Q F
      have h76 : EE E G E H := h41
      have h77 : EE F G F H := h11
      have h78 : EE E F E F := «cn:congruencereflexive» E F
      have h79 : CO E Q F := h73
      have h80 : EE E Q E Q := «cn:congruencereflexive» E Q
      have h81 : EE Q F Q F := «cn:congruencereflexive» Q F
      have h82 : EE E G E H := h41
      have h83 : EE F G F H := h11
      have h84 : EE E F E F := «cn:congruencereflexive» E F
      have h85 : NE E F := («lemma:betweennotequal» A E F h19).1
      have h86 : EE Q G Q H := «lemma:fiveline» E Q F E Q F G H h79 h80 h81 h82 h83 h84 h85
      have h88 : EE E G E H := h41
      have h89 : EE F G F H := h11
      have h90 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inl h19)))
      have h91 : EE E A E A := «cn:congruencereflexive» E A
      have h92 : EE A F A F := «cn:congruencereflexive» A F
      have h93 : EE A G A H := «lemma:fiveline» E A F E A F G H h90 h91 h92 h88 h89 h84 h85
      have h95 : EE G Q H Q := («lemma:congruenceflip» Q G Q H h86).1
      have h96 : EE G Q Q H := («lemma:congruenceflip» Q G Q H h86).2.1
      have h97 : EE G E H E := («lemma:congruenceflip» E G E H h88).1
      have h98 : NE A Q := («lemma:betweennotequal» A Q D h54).2.1
      have h99 : NE Q A := «lemma:inequalitysymmetric» A Q h98
      have h100 : EE G A H A := («lemma:congruenceflip» A G A H h93).1
      have h101 : EE H A G A := «lemma:congruencesymmetric» G A H A h100
      have h102 : EE H Q G Q := «lemma:congruencesymmetric» G Q H Q h95
      have h103 : BE H Q G := «axiom:betweennesssymmetry» G Q H h53
      have h105 : RR G Q A := ⟨H, h53, h95, h100, h99⟩
      have h106 : RR H Q A := ⟨G, h103, h102, h101, h99⟩
      have h108 : ¬(CR A K H D) := «proposition:III.07Bhelper» J E D A F K H h1 h7 h19 h5 h4 h8 h15 h12 h21
      have h111 : ¬(CR H D A K) := by
        intro h109
        have h110 : CR A K H D := «lemma:crosssymmetric» H D A K h109
        exact h35 h110
      have h112 : NE H K := «lemma:inequalitysymmetric» K H h15
      have h113 : EE F H F K := «lemma:congruencesymmetric» F K F H h12
      have h114 : NC A K D := («lemma:NCorder» A D K h16).2.2.2.1
      have h115 : ¬(CR A H K D) := «proposition:III.07Bhelper» J E D A F H K h1 h7 h19 h4 h5 h8 h112 h113 h114
      have h118 : ¬(CR H A K D) := by
        intro h116
        have h117 : CR A H K D := («lemma:crossflip» H A K D h116).1
        exact h115 h117
      have h120 : EE E H E D := h39
      have h121 : EE E A E D := h37
      have h122 : EE E D E A := «lemma:congruencesymmetric» E A E D h121
      have h123 : EE E H E A := «lemma:congruencetransitive» E H E D E A h120 h122
      have h124 : EE E K E D := «lemma:oncircle» J E E D K h1 h68 h5
      have h125 : EE E D E K := «lemma:congruencesymmetric» E K E D h124
      have h126 : EE E H E K := «lemma:congruencetransitive» E H E D E K h120 h125
      have h127 : EE E A E D := h37
      have h128 : NE H A := «lemma:inequalitysymmetric» A H h45
      have h129 : NE H K := h112
      have h130 : NE H D := h47
      have h131 : NE A K := «lemma:inequalitysymmetric» K A h17
      have h132 : NE A D := h46
      have h133 : NE K D := h18
      have h134 : NE E H := h23
      have h135 : CR H K A D := «postulate:cyclicquad» E H A K D h123 h126 h120 h128 h129 h130 h131 h132 h133 h134 h111 h118
      have h136 : CR K H A D := («lemma:crossflip» H K A D h135).1
      obtain ⟨S, h140⟩ := id h136
      have h141 : BE K S H := h140.1
      have h142 : BE A S D := h140.2
      have h143 : CO A S D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h142))))
      have h144 : CO A E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h145 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))
      have h146 : NE A E := («lemma:betweennotequal» A E F h19).2.1
      have h147 : CO E F D := «lemma:collinear4» A E F D h145 h144 h146
      have h148 : CO D F E := («lemma:collinearorder» E D F h67).2.1
      have h149 : CO D S A := («lemma:collinearorder» A S D h143).2.2.2.2
      have h150 : CO A D S := («lemma:collinearorder» D S A h149).2.2.1
      have h151 : CO A D E := («lemma:collinearorder» A E D h144).2.2.2.1
      have h152 : NE A D := («lemma:betweennotequal» A S D h142).2.2
      have h153 : CO D S E := «lemma:collinear4» A D S E h150 h151 h152
      have h154 : CO E D S := («lemma:collinearorder» D S E h153).2.2.1
      have h155 : CO E D F := («lemma:collinearorder» D E F h71).1
      have h156 : NE E D := («lemma:betweennotequal» A E D h7).1
      have h157 : CO D S F := «lemma:collinear4» E D S F h154 h155 h156
      have h158 : CO D E S := («lemma:collinearorder» E D S h154).1
      have h159 : CO D E F := («lemma:collinearorder» E D F h155).1
      have h160 : NE D E := «lemma:inequalitysymmetric» E D h156
      have h161 : CO E S F := «lemma:collinear4» D E S F h158 h159 h160
      have h162 : EE E S E S := «cn:congruencereflexive» E S
      have h163 : EE S F S F := «cn:congruencereflexive» S F
      have h164 : EE E K E D := «lemma:oncircle» J E E D K h1 h156 h5
      have h165 : EE E D E H := «lemma:congruencesymmetric» E H E D h120
      have h166 : EE E K E H := «lemma:congruencetransitive» E K E D E H h164 h165
      have h167 : EE F K F H := h12
      have h168 : EE E F E F := «cn:congruencereflexive» E F
      have h169 : CO E S F := h161
      have h170 : EE E S E S := «cn:congruencereflexive» E S
      have h171 : EE S F S F := «cn:congruencereflexive» S F
      have h172 : EE E F E F := «cn:congruencereflexive» E F
      have h173 : NE E F := («lemma:betweennotequal» A E F h19).1
      have h174 : EE S K S H := «lemma:fiveline» E S F E S F K H h169 h170 h171 h166 h167 h172 h173
      have h176 : CO E A F := Or.inr (Or.inr (Or.inr (Or.inl h19)))
      have h177 : EE E A E A := «cn:congruencereflexive» E A
      have h178 : EE A F A F := «cn:congruencereflexive» A F
      have h179 : EE A K A H := «lemma:fiveline» E A F E A F K H h176 h177 h178 h166 h167 h172 h173
      have h181 : EE K S H S := («lemma:congruenceflip» S K S H h174).1
      have h182 : EE K S S H := («lemma:congruenceflip» S K S H h174).2.1
      have h183 : EE K E H E := («lemma:congruenceflip» E K E H h166).1
      have h184 : NE A S := («lemma:betweennotequal» A S D h142).2.1
      have h185 : NE S A := «lemma:inequalitysymmetric» A S h184
      have h186 : EE K A H A := («lemma:congruenceflip» A K A H h179).1
      have h187 : EE H A K A := «lemma:congruencesymmetric» K A H A h186
      have h188 : EE H S K S := «lemma:congruencesymmetric» K S H S h181
      have h189 : BE H S K := «axiom:betweennesssymmetry» K S H h141
      have h191 : RR K S A := ⟨H, h141, h181, h186, h185⟩
      have h192 : RR H S A := ⟨K, h189, h188, h187, h185⟩
      have h193 : RR H Q A := h106
      have h195 : RR A Q H := «lemma:8.2» H Q A h193
      have h196 : RR A S H := «lemma:8.2» H S A h192
      have h198 : CO A Q D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h54))))
      have h199 : CO D A Q := («lemma:collinearorder» A D Q h62).1
      have h200 : CO A S D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h142))))
      have h201 : CO D A S := («lemma:collinearorder» A D S h150).1
      have h202 : NE D A := «lemma:inequalitysymmetric» A D h152
      have h203 : CO A Q S := «lemma:collinear4» D A Q S h199 h201 h202
      have h204 : Q = S := «lemma:droppedperpendicularunique» A Q H S h195 h196 h203
      have h205 : S = Q := «lemma:equalitysymmetric» Q S h204
      have h206 : BE H Q K := by subst h204; exact h189
      have h207 : BE H Q G := h103
      have h208 : EE H Q K Q := by subst h204; exact h188
      have h209 : EE Q G Q H := h86
      have h210 : EE Q H Q G := «lemma:congruencesymmetric» Q G Q H h209
      have h211 : EE H Q G Q := («lemma:congruenceflip» Q H Q G h210).1
      have h212 : EE G Q H Q := «lemma:congruencesymmetric» H Q G Q h211
      have h213 : EE G Q K Q := «lemma:congruencetransitive» G Q H Q K Q h212 h208
      have h214 : BE H Q G := h103
      have h215 : BE H Q K := h206
      have h216 : NE H Q := («lemma:betweennotequal» H Q K h215).2.1
      have h217 : BE H Q G := h103
      have h218 : BE H Q K := h206
      have h219 : EE Q G Q K := («lemma:congruenceflip» G Q K Q h213).1
      have h220 : G = K := «lemma:extensionunique» H Q G K h217 h218 h219
      have h221 : K = G := «lemma:equalitysymmetric» G K h220
      have h222 : NE K G := h34
      exact h222 h221
    exact Classical.byContradiction hf
  exact h223

end Euclid
