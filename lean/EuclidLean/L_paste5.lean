import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_crisscross
import EuclidLean.L_crossimpliesopposite
import EuclidLean.L_diagonalsmeet
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_parallelNC
import EuclidLean.L_paralleldef2B
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_samenotopposite
import EuclidLean.L_sameside2
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paste5» (B M L D b m l d C E c e : 𝕄) (h1 : EF B M L D b m l d) (h2 : EF M C E L m c e l) (h3 : BE B M C) (h4 : BE b m c) (h5 : BE E L D) (h6 : BE e l d) (h7 : RE M C E L) (h8 : RE m c e l) :
    EF B C E D b c e d := by
  have h9 : PG M C E L := «lemma:rectangleparallelogram» M C E L h7
  have h10 : PG m c e l := «lemma:rectangleparallelogram» m c e l h8
  obtain ⟨P, h11⟩ := «lemma:diagonalsmeet» M C E L h9
  obtain ⟨p, h12⟩ := «lemma:diagonalsmeet» m c e l h10
  have h13 : BE M P E := h11.1
  have h14 : BE C P L := h11.2
  have h15 : BE m p e := h12.1
  have h16 : BE c p l := h12.2
  have h17 : PR M C E L := h9.1
  have h18 : NC M C L := («lemma:parallelNC» M C E L h17).2.2.2
  have h19 : PR m c e l := h10.1
  have h20 : NC m c l := («lemma:parallelNC» m c e l h19).2.2.2
  have h21 : TC C M L L E C := («proposition:34» M C E L h9).2.2.2.2
  have h22 : TC c m l l e c := («proposition:34» m c e l h10).2.2.2.2
  have h23 : ET C M L L E C := «axiom:congruentequal» C M L L E C h21
  have h24 : ET c m l l e c := «axiom:congruentequal» c m l l e c h22
  have h25 : CR M E C L := h7.2.2.2.2
  have h26 : CR m e c l := h8.2.2.2.2
  have h27 : ET c m l c l e := («axiom:ETpermutation» c m l l e c h24).2.2.2.2
  have h28 : ET c l e c m l := «axiom:ETsymmetric» c m l c l e h27
  have h29 : ET c l e m c l := («axiom:ETpermutation» c l e c m l h28).2.2.1
  have h30 : ET m c l c l e := «axiom:ETsymmetric» c l e m c l h29
  have h31 : ET C M L C L E := («axiom:ETpermutation» C M L L E C h23).2.2.2.2
  have h32 : ET C L E C M L := «axiom:ETsymmetric» C M L C L E h31
  have h33 : ET C L E M C L := («axiom:ETpermutation» C L E C M L h32).2.2.1
  have h34 : ET M C L C L E := «axiom:ETsymmetric» C L E M C L h33
  have h35 : OS M C L E := («lemma:crossimpliesopposite» M E C L h25 h18).1
  have h36 : OS m c l e := («lemma:crossimpliesopposite» m e c l h26 h20).1
  have h37 : ET M C L m c l := «axiom:halvesofequals» M C L E m c l e h34 h35 h30 h36 h2
  have h38 : EF M C E L e c m l := («axiom:EFpermutation» M C E L m c e l h2).2.2.2.2.2.1
  have h39 : EF e c m l M C E L := «axiom:EFsymmetric» M C E L e c m l h38
  have h40 : EF e c m l E C M L := («axiom:EFpermutation» e c m l M C E L h39).2.2.2.2.2.1
  have h41 : EF E C M L e c m l := «axiom:EFsymmetric» e c m l E C M L h40
  have h42 : OS E C L M := «lemma:oppositesidesymmetric» M C L E h35
  have h43 : OS e c l m := «lemma:oppositesidesymmetric» m c l e h36
  have h44 : ET M C L E C L := («axiom:ETpermutation» M C L C L E h34).2.2.2.2
  have h45 : ET E C L M C L := «axiom:ETsymmetric» M C L E C L h44
  have h46 : ET E C L C L M := («axiom:ETpermutation» E C L M C L h45).1
  have h47 : ET m c l e c l := («axiom:ETpermutation» m c l c l e h30).2.2.2.2
  have h48 : ET e c l m c l := «axiom:ETsymmetric» m c l e c l h47
  have h49 : ET e c l c l m := («axiom:ETpermutation» e c l m c l h48).1
  have h50 : ET E C L e c l := «axiom:halvesofequals» E C L M e c l m h46 h42 h49 h43 h41
  have h51 : EF B M L D d b m l := («axiom:EFpermutation» B M L D b m l d h1).2.2.2.2.1
  have h52 : EF d b m l B M L D := «axiom:EFsymmetric» B M L D d b m l h51
  have h53 : EF d b m l D B M L := («axiom:EFpermutation» d b m l B M L D h52).2.2.2.2.1
  have h54 : EF D B M L d b m l := «axiom:EFsymmetric» d b m l D B M L h53
  have h55 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h56 : CO M C B := («lemma:collinearorder» B M C h55).2.1
  have h57 : NE B C := («lemma:betweennotequal» B M C h3).2.2
  have h58 : PR E L M C := «lemma:parallelsymmetric» M C E L h17
  have h59 : PR E L B C := «lemma:collinearparallel» E L M C B h58 h56 h57
  have h60 : PR B C E L := «lemma:parallelsymmetric» E L B C h59
  have h61 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h62 : NE L D := («lemma:betweennotequal» E L D h5).1
  have h63 : NE D L := «lemma:inequalitysymmetric» L D h62
  have h64 : PR B C D L := «lemma:collinearparallel» B C E L D h60 h61 h63
  have h65 : NE E L := («lemma:betweennotequal» E L D h5).2.1
  have h66 : NE M C := («lemma:betweennotequal» B M C h3).1
  have h113 : ¬(CR B D C L) := by
    intro h67
    have h74 : NC C L M := by
      have hf : (CO C L M) → False := by
        intro h68
        have h69 : CO M C L := («lemma:collinearorder» C L M h68).2.2.1
        have h70 : L = L := «cn:equalityreflexive» L
        have h71 : CO E L L := Or.inr (Or.inr (Or.inl h70))
        have h72 : ME E L M C := ⟨L, h65, h66, h71, h69⟩
        obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h73'⟩ := id h58
        have h73 : ¬(ME E L M C) := h73'.2.2.2.2.2.2.2.2.1
        exact h73 h72
      exact nc_of_not_co hf
    have h87 : NC C L D := by
      have hf : (CO C L D) → False := by
        intro h75
        have h76 : CO D L C := («lemma:collinearorder» C L D h75).2.2.2.2
        have h77 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        have h78 : CO D L E := («lemma:collinearorder» E L D h77).2.2.2.2
        have h79 : NE L D := («lemma:betweennotequal» E L D h5).1
        have h80 : NE D L := «lemma:inequalitysymmetric» L D h79
        have h81 : CO L E C := «lemma:collinear4» D L E C h78 h76 h80
        have h82 : CO E L C := («lemma:collinearorder» L E C h81).1
        have h83 : C = C := «cn:equalityreflexive» C
        have h84 : CO M C C := Or.inr (Or.inr (Or.inl h83))
        have h85 : ME E L M C := ⟨C, h65, h66, h82, h84⟩
        obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h86'⟩ := id h58
        have h86 : ¬(ME E L M C) := h86'.2.2.2.2.2.2.2.2.1
        exact h86 h85
      exact nc_of_not_co hf
    have h88 : L = L := «cn:equalityreflexive» L
    have h89 : CO C L L := Or.inr (Or.inr (Or.inl h88))
    have h90 : BE D L E := «axiom:betweennesssymmetry» E L D h5
    have h91 : BE M P E := h11.1
    have h92 : CO C L P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h14)))))
    have h93 : SS D M C L := ⟨E, L, P, h89, h92, h90, h91, h87, h74⟩
    have h94 : BE C M B := «axiom:betweennesssymmetry» B M C h3
    have h95 : NE C M := («lemma:betweennotequal» C M B h94).2.1
    have h96 : RA C M B := «lemma:ray4» C B M (Or.inr (Or.inr (h94))) h95
    have h97 : C = C := «cn:equalityreflexive» C
    have h98 : CO C C L := Or.inl h97
    have h99 : SS D B C L := «lemma:sameside2» D M C L C B h93 h98 h96
    have h100 : SS B D C L := («lemma:samesidesymmetric» D B C L h99).1
    have h101 : ¬(OS B C L D) := «lemma:samenotopposite» B D C L h100
    have h111 : NC B C L := by
      have hf : (CO B C L) → False := by
        intro h102
        have h103 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        have h104 : CO B C M := («lemma:collinearorder» B M C h103).2.2.2.1
        have h105 : NE B C := («lemma:betweennotequal» B M C h3).2.2
        have h106 : CO C M L := «lemma:collinear4» B C M L h104 h102 h105
        have h107 : CO M C L := («lemma:collinearorder» C M L h106).1
        have h108 : CO E L L := Or.inr (Or.inr (Or.inl h88))
        have h109 : ME E L M C := ⟨L, h65, h66, h108, h107⟩
        obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h110'⟩ := id h58
        have h110 : ¬(ME E L M C) := h110'.2.2.2.2.2.2.2.2.1
        exact h110 h109
      exact nc_of_not_co hf
    have h112 : OS B C L D := («lemma:crossimpliesopposite» B D C L h67 h111).1
    exact h101 h112
  have h114 : PR B C D L := h64
  have h115 : CR B L D C := «lemma:crisscross» B C D L h114 h113
  obtain ⟨R, h116⟩ := id h115
  have h117 : BE D R C := h116.2
  have h118 : BE B R L := h116.1
  have h121 : CO b m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h122 : CO m c b := («lemma:collinearorder» b m c h121).2.1
  have h123 : NE b c := («lemma:betweennotequal» b m c h4).2.2
  have h124 : PR e l m c := «lemma:parallelsymmetric» m c e l h19
  have h125 : PR e l b c := «lemma:collinearparallel» e l m c b h124 h122 h123
  have h126 : PR b c e l := «lemma:parallelsymmetric» e l b c h125
  have h127 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h128 : NE l d := («lemma:betweennotequal» e l d h6).1
  have h129 : NE d l := «lemma:inequalitysymmetric» l d h128
  have h130 : PR b c d l := «lemma:collinearparallel» b c e l d h126 h127 h129
  have h131 : NE e l := («lemma:betweennotequal» e l d h6).2.1
  have h132 : NE m c := («lemma:betweennotequal» b m c h4).1
  have h179 : ¬(CR b d c l) := by
    intro h133
    have h140 : NC c l m := by
      have hf : (CO c l m) → False := by
        intro h134
        have h135 : CO m c l := («lemma:collinearorder» c l m h134).2.2.1
        have h136 : l = l := «cn:equalityreflexive» l
        have h137 : CO e l l := Or.inr (Or.inr (Or.inl h136))
        have h138 : ME e l m c := ⟨l, h131, h132, h137, h135⟩
        obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h139'⟩ := id h124
        have h139 : ¬(ME e l m c) := h139'.2.2.2.2.2.2.2.2.1
        exact h139 h138
      exact nc_of_not_co hf
    have h153 : NC c l d := by
      have hf : (CO c l d) → False := by
        intro h141
        have h142 : CO d l c := («lemma:collinearorder» c l d h141).2.2.2.2
        have h143 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
        have h144 : CO d l e := («lemma:collinearorder» e l d h143).2.2.2.2
        have h145 : NE l d := («lemma:betweennotequal» e l d h6).1
        have h146 : NE d l := «lemma:inequalitysymmetric» l d h145
        have h147 : CO l e c := «lemma:collinear4» d l e c h144 h142 h146
        have h148 : CO e l c := («lemma:collinearorder» l e c h147).1
        have h149 : c = c := «cn:equalityreflexive» c
        have h150 : CO m c c := Or.inr (Or.inr (Or.inl h149))
        have h151 : ME e l m c := ⟨c, h131, h132, h148, h150⟩
        obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h152'⟩ := id h124
        have h152 : ¬(ME e l m c) := h152'.2.2.2.2.2.2.2.2.1
        exact h152 h151
      exact nc_of_not_co hf
    have h154 : l = l := «cn:equalityreflexive» l
    have h155 : CO c l l := Or.inr (Or.inr (Or.inl h154))
    have h156 : BE d l e := «axiom:betweennesssymmetry» e l d h6
    have h157 : BE m p e := h12.1
    have h158 : CO c l p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h16)))))
    have h159 : SS d m c l := ⟨e, l, p, h155, h158, h156, h157, h153, h140⟩
    have h160 : BE c m b := «axiom:betweennesssymmetry» b m c h4
    have h161 : NE c m := («lemma:betweennotequal» c m b h160).2.1
    have h162 : RA c m b := «lemma:ray4» c b m (Or.inr (Or.inr (h160))) h161
    have h163 : c = c := «cn:equalityreflexive» c
    have h164 : CO c c l := Or.inl h163
    have h165 : SS d b c l := «lemma:sameside2» d m c l c b h159 h164 h162
    have h166 : SS b d c l := («lemma:samesidesymmetric» d b c l h165).1
    have h167 : ¬(OS b c l d) := «lemma:samenotopposite» b d c l h166
    have h177 : NC b c l := by
      have hf : (CO b c l) → False := by
        intro h168
        have h169 : CO b m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        have h170 : CO b c m := («lemma:collinearorder» b m c h169).2.2.2.1
        have h171 : NE b c := («lemma:betweennotequal» b m c h4).2.2
        have h172 : CO c m l := «lemma:collinear4» b c m l h170 h168 h171
        have h173 : CO m c l := («lemma:collinearorder» c m l h172).1
        have h174 : CO e l l := Or.inr (Or.inr (Or.inl h154))
        have h175 : ME e l m c := ⟨l, h131, h132, h174, h173⟩
        obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h176'⟩ := id h124
        have h176 : ¬(ME e l m c) := h176'.2.2.2.2.2.2.2.2.1
        exact h176 h175
      exact nc_of_not_co hf
    have h178 : OS b c l d := («lemma:crossimpliesopposite» b d c l h133 h177).1
    exact h167 h178
  have h180 : PR b c d l := h130
  have h181 : CR b l d c := «lemma:crisscross» b c d l h180 h179
  obtain ⟨r, h182⟩ := id h181
  have h183 : BE d r c := h182.2
  have h184 : BE b r l := h182.1
  have h185 : EF D B C L d b c l := «axiom:paste2» B M C b m c L l D d R r h3 h4 h37 h54 h117 h118 h183 h184
  have h186 : EF D B C L b d l c := («axiom:EFpermutation» D B C L d b c l h185).2.2.2.1
  have h187 : EF b d l c D B C L := «axiom:EFsymmetric» D B C L b d l c h186
  have h188 : EF b d l c B D L C := («axiom:EFpermutation» b d l c D B C L h187).2.2.2.1
  have h189 : EF B D L C b d l c := «axiom:EFsymmetric» b d l c B D L C h188
  have h190 : ET E C L l e c := («axiom:ETpermutation» E C L e c l h50).2.2.2.2
  have h191 : ET l e c E C L := «axiom:ETsymmetric» E C L l e c h190
  have h192 : ET l e c L E C := («axiom:ETpermutation» l e c E C L h191).2.2.2.2
  have h193 : ET L E C l e c := «axiom:ETsymmetric» l e c L E C h192
  have h194 : BE D L E := «axiom:betweennesssymmetry» E L D h5
  have h195 : BE d l e := «axiom:betweennesssymmetry» e l d h6
  have h196 : PR B C E L := h60
  have h197 : PR B C L E := («lemma:parallelflip» B C E L h196).2.1
  have h198 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h199 : CO L E D := («lemma:collinearorder» E L D h198).1
  have h200 : NE E D := («lemma:betweennotequal» E L D h5).2.2
  have h201 : NE D E := «lemma:inequalitysymmetric» E D h200
  have h202 : PR B C D E := «lemma:collinearparallel» B C L E D h197 h199 h201
  have h203 : PR M L C E := h9.2
  have h204 : PR C E M L := «lemma:parallelsymmetric» M L C E h203
  have h205 : TP C E M L := «lemma:paralleldef2B» C E M L h204
  have h206 : SS M L C E := h205.2.2.2
  have h207 : SS L M C E := («lemma:samesidesymmetric» M L C E h206).1
  have h208 : NE M C := («lemma:betweennotequal» B M C h3).1
  have h209 : NE C M := «lemma:inequalitysymmetric» M C h208
  have h210 : BE C M B := «axiom:betweennesssymmetry» B M C h3
  have h211 : RA C M B := «lemma:ray4» C B M (Or.inr (Or.inr (h210))) h209
  have h212 : C = C := «cn:equalityreflexive» C
  have h213 : CO C C E := Or.inl h212
  have h214 : SS L B C E := «lemma:sameside2» L M C E C B h207 h213 h211
  have h215 : SS B L C E := («lemma:samesidesymmetric» L B C E h214).1
  have h216 : NE E L := («lemma:betweennotequal» E L D h5).2.1
  have h217 : RA E L D := «lemma:ray4» E D L (Or.inr (Or.inr (h5))) h216
  have h218 : E = E := «cn:equalityreflexive» E
  have h219 : CO C E E := Or.inr (Or.inr (Or.inl h218))
  have h220 : SS B D C E := «lemma:sameside2» B L C E E D h215 h219 h217
  have h221 : SS D B C E := («lemma:samesidesymmetric» B D C E h220).1
  have h231 : ¬(CR B D C E) := by
    intro h222
    have h228 : NC B C E := by
      have hf : (CO B C E) → False := by
        intro h223
        have h224 : E = E := «cn:equalityreflexive» E
        have h225 : CO D E E := Or.inr (Or.inr (Or.inl h224))
        have h226 : ME B C D E := ⟨E, h57, h201, h223, h225⟩
        obtain ⟨v31_U, v32_V, v33_u, v34_v, v35_X, h227'⟩ := id h202
        have h227 : ¬(ME B C D E) := h227'.2.2.2.2.2.2.2.2.1
        exact h227 h226
      exact nc_of_not_co hf
    have h229 : OS B C E D := («lemma:crossimpliesopposite» B D C E h222 h228).1
    have h230 : ¬(OS B C E D) := «lemma:samenotopposite» B D C E h220
    exact h230 h229
  have h232 : CR B E D C := «lemma:crisscross» B C D E h202 h231
  obtain ⟨T, h233⟩ := id h232
  have h234 : BE B T E := h233.1
  have h235 : BE D T C := h233.2
  have h236 : PR b c e l := h126
  have h237 : PR b c l e := («lemma:parallelflip» b c e l h236).2.1
  have h238 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h239 : CO l e d := («lemma:collinearorder» e l d h238).1
  have h240 : NE e d := («lemma:betweennotequal» e l d h6).2.2
  have h241 : NE d e := «lemma:inequalitysymmetric» e d h240
  have h242 : PR b c d e := «lemma:collinearparallel» b c l e d h237 h239 h241
  have h243 : PR m l c e := h10.2
  have h244 : PR c e m l := «lemma:parallelsymmetric» m l c e h243
  have h245 : TP c e m l := «lemma:paralleldef2B» c e m l h244
  have h246 : SS m l c e := h245.2.2.2
  have h247 : SS l m c e := («lemma:samesidesymmetric» m l c e h246).1
  have h248 : NE m c := («lemma:betweennotequal» b m c h4).1
  have h249 : NE c m := «lemma:inequalitysymmetric» m c h248
  have h250 : BE c m b := «axiom:betweennesssymmetry» b m c h4
  have h251 : RA c m b := «lemma:ray4» c b m (Or.inr (Or.inr (h250))) h249
  have h252 : c = c := «cn:equalityreflexive» c
  have h253 : CO c c e := Or.inl h252
  have h254 : SS l b c e := «lemma:sameside2» l m c e c b h247 h253 h251
  have h255 : SS b l c e := («lemma:samesidesymmetric» l b c e h254).1
  have h256 : NE e l := («lemma:betweennotequal» e l d h6).2.1
  have h257 : RA e l d := «lemma:ray4» e d l (Or.inr (Or.inr (h6))) h256
  have h258 : e = e := «cn:equalityreflexive» e
  have h259 : CO c e e := Or.inr (Or.inr (Or.inl h258))
  have h260 : SS b d c e := «lemma:sameside2» b l c e e d h255 h259 h257
  have h261 : SS d b c e := («lemma:samesidesymmetric» b d c e h260).1
  have h271 : ¬(CR b d c e) := by
    intro h262
    have h268 : NC b c e := by
      have hf : (CO b c e) → False := by
        intro h263
        have h264 : e = e := «cn:equalityreflexive» e
        have h265 : CO d e e := Or.inr (Or.inr (Or.inl h264))
        have h266 : ME b c d e := ⟨e, h123, h241, h263, h265⟩
        obtain ⟨v36_U, v37_V, v38_u, v39_v, v40_X, h267'⟩ := id h242
        have h267 : ¬(ME b c d e) := h267'.2.2.2.2.2.2.2.2.1
        exact h267 h266
      exact nc_of_not_co hf
    have h269 : OS b c e d := («lemma:crossimpliesopposite» b d c e h262 h268).1
    have h270 : ¬(OS b c e d) := «lemma:samenotopposite» b d c e h260
    exact h270 h269
  have h272 : CR b e d c := «lemma:crisscross» b c d e h242 h271
  obtain ⟨t, h273⟩ := id h272
  have h274 : BE b t e := h273.1
  have h275 : BE d t c := h273.2
  have h276 : EF B D E C b d e c := «axiom:paste2» D L E d l e C c B b T t h194 h195 h193 h189 h234 h235 h274 h275
  have h277 : EF B D E C b c e d := («axiom:EFpermutation» B D E C b d e c h276).2.2.2.2.2.2
  have h278 : EF b c e d B D E C := «axiom:EFsymmetric» B D E C b c e d h277
  have h279 : EF b c e d B C E D := («axiom:EFpermutation» b c e d B D E C h278).2.2.2.2.2.2
  have h280 : EF B C E D b c e d := «axiom:EFsymmetric» b c e d B C E D h279
  exact h280

end Euclid
