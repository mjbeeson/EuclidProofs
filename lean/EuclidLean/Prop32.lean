import EuclidLean.Basic
import EuclidLean.L_3_5b
import EuclidLean.L_3_6a
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearbetween
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_ray4
import EuclidLean.Prop29
import EuclidLean.Prop31short

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:32» (A B C D : 𝕄) (h1 : TR A B C) (h2 : BE B C D) :
    AS C A B A B C A C D := by
  have h3 : NC A B C := h1
  have h4 : NE B A := («lemma:NCdistinct» A B C h3).2.2.2.1
  have h5 : NE A B := «lemma:inequalitysymmetric» B A h4
  obtain ⟨F, h6⟩ := «lemma:extension» B A B A h4 h4
  have h7 : BE B A F := h6.1
  have h8 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h9 : CO A B F := («lemma:collinearorder» B A F h8).1
  have h10 : B = B := «cn:equalityreflexive» B
  have h11 : CO A B B := Or.inr (Or.inr (Or.inl h10))
  have h12 : NE B F := («lemma:betweennotequal» B A F h7).2.2
  have h13 : NE F B := «lemma:inequalitysymmetric» B F h12
  have h14 : NC F B C := «lemma:NChelper» A B C F B h3 h9 h11 h13
  have h15 : BE F A B := «axiom:betweennesssymmetry» B A F h7
  obtain ⟨E, H, S, h16⟩ := «proposition:31short» F A B C h15 h14
  have h17 : NE B C := («lemma:betweennotequal» B C D h2).2.1
  have h18 : NE C B := «lemma:inequalitysymmetric» B C h17
  obtain ⟨G, h19⟩ := «lemma:extension» C B C B h18 h18
  have h20 : NE C A := («lemma:NCdistinct» A B C h3).2.2.2.2.2
  obtain ⟨J, h21⟩ := «lemma:extension» C A C A h20 h20
  have h22 : NE A C := «lemma:inequalitysymmetric» C A h20
  obtain ⟨K, h23⟩ := «lemma:extension» A C A C h22 h22
  have h24 : BE A C K := h23.1
  obtain ⟨M, h25⟩ := «lemma:extension» A B A B h5 h5
  have h26 : BE A B M := h25.1
  have h27 : PR E H F B := h16.2.2.1
  have h28 : CO F B A := («lemma:collinearorder» B A F h8).2.2.1
  have h29 : PR E H A B := «lemma:collinearparallel» E H F B A h27 h28 h5
  have h30 : BE E C H := h16.1
  have h31 : BE K C A := «axiom:betweennesssymmetry» A C K h24
  have h32 : BE E S B := h16.2.2.2.1
  have h33 : BE C S A := h16.2.2.2.2
  have h34 : CO C S A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h33))))
  have h35 : CO C A S := («lemma:collinearorder» C S A h34).2.2.2.1
  have h36 : NC A C B := («lemma:NCorder» A B C h3).2.2.2.1
  have h37 : CO A C S := («lemma:collinearorder» C A S h35).1
  have h38 : NE C S := («lemma:betweennotequal» C S A h33).2.1
  have h39 : NE S C := «lemma:inequalitysymmetric» C S h38
  have h40 : C = C := «cn:equalityreflexive» C
  have h41 : CO A C C := Or.inr (Or.inr (Or.inl h40))
  have h42 : NC S C B := «lemma:NChelper» A C B S C h36 h37 h41 h39
  have h43 : NC B S C := («lemma:NCorder» S C B h42).2.2.1
  have h44 : CO E S B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h32))))
  have h45 : CO B S E := («lemma:collinearorder» E S B h44).2.2.2.2
  have h46 : B = B := «cn:equalityreflexive» B
  have h47 : CO B S B := Or.inr (Or.inl h46)
  have h48 : BE B S E := «axiom:betweennesssymmetry» E S B h32
  have h49 : NE B E := («lemma:betweennotequal» B S E h48).2.2
  have h50 : NC B E C := «lemma:NChelper» B S C B E h43 h47 h45 h49
  have h51 : CO B E S := («lemma:collinearorder» E S B h44).2.2.1
  have h52 : E = E := «cn:equalityreflexive» E
  have h53 : CO B E E := Or.inr (Or.inr (Or.inl h52))
  have h54 : NE S E := («lemma:betweennotequal» B S E h48).1
  have h55 : NC S E C := «lemma:NChelper» B E C S E h50 h51 h53 h54
  have h56 : NC S C E := («lemma:NCorder» S E C h55).2.2.2.1
  have h57 : CO S C C := Or.inr (Or.inr (Or.inl h40))
  have h58 : CO C S A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h33))))
  have h59 : CO S C A := («lemma:collinearorder» C S A h58).1
  have h60 : NE C A := («lemma:betweennotequal» K C A h31).1
  have h61 : NC C A E := «lemma:NChelper» S C E C A h56 h57 h59 h60
  have h62 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))
  have h63 : CO B A M := («lemma:collinearorder» A B M h62).1
  have h64 : PR E H B A := («lemma:parallelflip» E H A B h29).2.1
  have h65 : NE A M := («lemma:betweennotequal» A B M h26).2.2
  have h66 : NE M A := «lemma:inequalitysymmetric» A M h65
  have h67 : PR E H M A := «lemma:collinearparallel» E H B A M h64 h63 h66
  have h68 : BE H C E := «axiom:betweennesssymmetry» E C H h30
  have h69 : BE M B A := «axiom:betweennesssymmetry» A B M h26
  have h70 : BE F A B := «axiom:betweennesssymmetry» B A F h7
  have h71 : BE D C B := «axiom:betweennesssymmetry» B C D h2
  have h72 : NC B C A := («lemma:NCorder» A B C h3).2.1
  have h73 : BE C S A := h16.2.2.2.2
  have h74 : BE B S E := h48
  have h75 : NC A C B := («lemma:NCorder» A B C h3).2.2.2.1
  have h76 : A = A := «cn:equalityreflexive» A
  have h77 : NE B E := («lemma:betweennotequal» B S E h74).2.2
  have h78 : BE E C H := «axiom:betweennesssymmetry» H C E h68
  have h79 : BE A S C := «axiom:betweennesssymmetry» C S A h73
  have h80 : NC C A E := h61
  have h81 : NC C E A := («lemma:NCorder» C A E h80).2.2.2.1
  have h82 : CO C E H := Or.inr (Or.inr (Or.inr (Or.inl h78)))
  have h83 : CO C E E := Or.inr (Or.inr (Or.inl h52))
  have h84 : NE E H := («lemma:betweennotequal» E C H h78).2.2
  have h85 : NE H E := «lemma:inequalitysymmetric» E H h84
  have h86 : NC H E A := «lemma:NChelper» C E A H E h81 h82 h83 h85
  have h87 : NC E H A := («lemma:NCorder» H E A h86).1
  obtain ⟨Q, h88⟩ := «postulate:Pasch-outer» A S C E H h79 h78 h87
  have h89 : BE A Q H := h88.1
  have h90 : BE E S Q := h88.2
  have h91 : CO E S Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h90))))
  have h92 : CO S E B := («lemma:collinearorder» E S B h44).1
  have h93 : CO S E Q := («lemma:collinearorder» E S Q h91).1
  have h94 : NE S E := h54
  have h95 : CO E B Q := «lemma:collinear4» S E B Q h92 h93 h94
  have h96 : CO B E Q := («lemma:collinearorder» E B Q h95).1
  have h97 : NE H E := («lemma:betweennotequal» H C E h68).2.2
  have h98 : NE C E := («lemma:betweennotequal» H C E h68).1
  obtain ⟨L, h99⟩ := «lemma:extension» H E C E h97 h98
  have h100 : BE H E L := h99.1
  have h101 : BE L E H := «axiom:betweennesssymmetry» H E L h100
  have h102 : CO L E H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h101))))
  have h103 : NE L H := («lemma:betweennotequal» L E H h101).2.2
  have h104 : NE E H := («lemma:betweennotequal» L E H h101).1
  have h105 : BE A B M := h25.1
  have h106 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h105))))
  have h107 : NE A M := («lemma:betweennotequal» A B M h105).2.2
  have h108 : NE A B := («lemma:betweennotequal» F A B h70).1
  have h132 : ¬(ME A M L H) := by
    intro h109
    obtain ⟨c, h110⟩ := id h109
    have h111 : CO A M c := h110.2.2.1
    have h112 : CO L H c := h110.2.2.2
    have h113 : CO H E L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h100))))
    have h114 : CO L H E := («lemma:collinearorder» H E L h113).2.2.1
    have h115 : NE H L := («lemma:betweennotequal» H E L h100).2.2
    have h116 : NE L H := «lemma:inequalitysymmetric» H L h115
    have h117 : CO H c E := «lemma:collinear4» L H c E h112 h114 h116
    have h118 : CO E H c := («lemma:collinearorder» H c E h117).2.2.1
    have h119 : CO A B M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h105))))
    have h120 : CO M A B := («lemma:collinearorder» A B M h119).2.2.1
    have h121 : CO M A c := («lemma:collinearorder» A M c h111).1
    have h122 : NE A M := («lemma:betweennotequal» A B M h105).2.2
    have h123 : NE M A := «lemma:inequalitysymmetric» A M h122
    have h124 : CO A B c := «lemma:collinear4» M A B c h120 h121 h123
    have h125 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
    have h126 : CO A B F := («lemma:collinearorder» B A F h125).1
    have h127 : CO B c F := «lemma:collinear4» A B c F h124 h126 h108
    have h128 : CO F B c := («lemma:collinearorder» B c F h127).2.2.1
    have h129 : (NE E H) ∧ (NE F B) ∧ (CO E H c) ∧ (CO F B c) := ⟨h84, h13, h118, h128⟩
    have h130 : ME E H F B := ⟨c, h104, h13, h118, h128⟩
    obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h131'⟩ := id h27
    have h131 : ¬(ME E H F B) := h131'.2.2.2.2.2.2.2.2.1
    exact h131 h130
  have h133 : BE B Q E := «lemma:collinearbetween» A B M L E H Q h106 h102 h107 h103 h108 h104 h132 h89 h96
  have h134 : NC A H E := («lemma:NCorder» H E A h86).2.2.1
  have h135 : CO A Q H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h89))))
  have h136 : CO A H Q := («lemma:collinearorder» A Q H h135).2.2.2.1
  have h137 : H = H := «cn:equalityreflexive» H
  have h138 : CO A H H := Or.inr (Or.inr (Or.inl h137))
  have h139 : NE Q H := («lemma:betweennotequal» A Q H h89).1
  have h140 : NC Q H E := «lemma:NChelper» A H E Q H h134 h136 h138 h139
  have h141 : NC Q E H := («lemma:NCorder» Q H E h140).2.2.2.1
  have h142 : E = E := «cn:equalityreflexive» E
  have h143 : CO Q E E := Or.inr (Or.inr (Or.inl h142))
  have h144 : CO Q E B := («lemma:collinearorder» E B Q h95).2.2.1
  have h145 : NC B E H := «lemma:NChelper» Q E H B E h141 h144 h143 h77
  obtain ⟨T, h146⟩ := «postulate:Pasch-inner» B Q E H C h133 h68 h145
  have h147 : BE B T C := h146.1
  have h148 : BE H T Q := h146.2
  have h149 : BE Q T H := «axiom:betweennesssymmetry» H T Q h148
  have h150 : BE A Q H := h88.1
  have h151 : BE A T H := «lemma:3.5b» A Q H T h150 h149
  have h152 : CO B T C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h147))))
  have h153 : CO C B T := («lemma:collinearorder» B T C h152).2.2.1
  have h154 : NC C B A := («lemma:NCorder» B C A h72).1
  have h155 : OS A C B H := ⟨T, h151, h153, h154⟩
  have h156 : OS H C B A := «lemma:oppositesidesymmetric» A C B H h155
  have h157 : PR H E M A := («lemma:parallelflip» E H M A h67).1
  have h158 : BE H C E := h68
  have h159 : BE M B A := h69
  have h160 : EA E C A C A B := h16.2.1
  have h161 : EA A C E B A C := «lemma:equalanglesflip» E C A C A B h160
  have h162 : (EA H C B C B A) ∧ (EA D C E C B A) ∧ (RT E C B C B A) := «proposition:29» H E M A C B D h157 h158 h159 h71 h156
  have h163 : EA D C E C B A := h162.2.1
  have h164 : EA C B A A B C := «lemma:ABCequalsCBA» C B A h154
  have h165 : EA D C E A B C := «lemma:equalanglestransitive» D C E C B A A B C h163 h164
  have h166 : BE B T C := h146.1
  have h167 : BE B C D := h2
  have h168 : BE T C D := «lemma:3.6a» B T C D h166 h167
  have h169 : NE T D := («lemma:betweennotequal» T C D h168).2.2
  have h170 : NC B C A := («lemma:NCorder» C B A h154).1
  have h171 : CO B C T := («lemma:collinearorder» C B T h153).1
  have h172 : CO B C D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h167))))
  have h173 : NC T D A := «lemma:NChelper» B C A T D h170 h171 h172 h169
  have h174 : NC A T D := («lemma:NCorder» T D A h173).2.2.1
  have h175 : CO A T A := Or.inr (Or.inl h76)
  have h176 : CO A T H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h151))))
  have h177 : NE A H := («lemma:betweennotequal» A T H h151).2.2
  have h178 : NC A H D := «lemma:NChelper» A T D A H h174 h175 h176 h177
  have h179 : NC H A D := («lemma:NCorder» A H D h178).1
  have h180 : BE H T A := «axiom:betweennesssymmetry» A T H h151
  have h181 : BE D C T := «axiom:betweennesssymmetry» T C D h168
  obtain ⟨R, h182⟩ := «postulate:Pasch-outer» D C T H A h181 h180 h179
  have h183 : BE D R A := h182.1
  have h184 : BE H C R := h182.2
  have h185 : RA C E R := ⟨H, h184, h158⟩
  have h186 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h76)) h60
  have h187 : NE C D := («lemma:betweennotequal» T C D h168).1
  have h188 : D = D := «cn:equalityreflexive» D
  have h189 : BE A R D := «axiom:betweennesssymmetry» D R A h183
  have h190 : EA B A C A C E := «lemma:equalanglessymmetric» A C E B A C h161
  have h191 : EA B A C A C R := «lemma:equalangleshelper» B A C A C E A R h190 h186 h185
  have h192 : NC C A B := («lemma:NCorder» A C B h75).1
  have h193 : EA C A B B A C := «lemma:ABCequalsCBA» C A B h192
  have h194 : EA C A B A C R := «lemma:equalanglestransitive» C A B B A C A C R h193 h191
  have h195 : BE A R D := h189
  have h196 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h188)) h187
  have h197 : EA A B C D C E := «lemma:equalanglessymmetric» D C E A B C h165
  have h198 : EA A B C D C R := «lemma:equalangleshelper» A B C D C E D R h197 h196 h185
  have h199 : NC A D H := («lemma:NCorder» H A D h179).2.1
  have h200 : CO D R A := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h183))))
  have h201 : CO A D R := («lemma:collinearorder» D R A h200).2.2.1
  have h202 : D = D := «cn:equalityreflexive» D
  have h203 : CO A D D := Or.inr (Or.inr (Or.inl h202))
  have h204 : NE D R := («lemma:betweennotequal» D R A h183).2.1
  have h205 : NE R D := «lemma:inequalitysymmetric» D R h204
  have h206 : NC R D H := «lemma:NChelper» A D H R D h199 h201 h203 h205
  have h207 : NC R H D := («lemma:NCorder» R D H h206).2.2.2.1
  have h208 : CO H C R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h184))))
  have h209 : CO R H C := («lemma:collinearorder» H C R h208).2.2.1
  have h210 : R = R := «cn:equalityreflexive» R
  have h211 : CO R H R := Or.inr (Or.inl h210)
  have h212 : NE C R := («lemma:betweennotequal» H C R h184).1
  have h213 : NE R C := «lemma:inequalitysymmetric» C R h212
  have h214 : NC R C D := «lemma:NChelper» R H D R C h207 h211 h209 h213
  have h215 : NC D C R := («lemma:NCorder» R C D h214).2.2.2.2
  have h216 : EA D C R R C D := «lemma:ABCequalsCBA» D C R h215
  have h217 : EA A B C R C D := «lemma:equalanglestransitive» A B C D C R R C D h198 h216
  have h218 : (EA C A B A C R) ∧ (EA A B C R C D) ∧ (BE A R D) := ⟨h194, h217, h189⟩
  have h219 : AS C A B A B C A C D := ⟨R, h194, h217, h195⟩
  exact h219

end Euclid
