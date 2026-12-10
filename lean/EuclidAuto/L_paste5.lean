import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crisscross
import EuclidAuto.L_crossimpliesopposite
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_ray4
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_samenotopposite
import EuclidAuto.L_sameside2
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:paste5» (B M L D b m l d C E c e : 𝕄) (h1 : EF B M L D b m l d) (h2 : EF M C E L m c e l) (h3 : BE B M C) (h4 : BE b m c) (h5 : BE E L D) (h6 : BE e l d) (h7 : RE M C E L) (h8 : RE m c e l) :
    EF B C E D b c e d := by
  have h9 : PG M C E L := «lemma:rectangleparallelogram» M C E L h7
  have h10 : PG m c e l := «lemma:rectangleparallelogram» m c e l h8
  obtain ⟨P, h11⟩ := «lemma:diagonalsmeet» M C E L h9
  obtain ⟨p, h12⟩ := «lemma:diagonalsmeet» m c e l h10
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
  have h59 : PR E L B C := «lemma:collinearparallel» E L M C B (by bk) (by bk) (by bk)
  have h61 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h64 : PR B C D L := «lemma:collinearparallel» B C E L D (by bk) h61 (by bk)
  have h113 : ¬(CR B D C L) := by
    intro h67
    have h74 : NC C L M := by
      have hf : (CO C L M) → False := by
        intro h68
        have h71 : CO E L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
        have h72 : ME E L M C := ⟨L, (show NE E L by bk), (show NE M C by bk), h71, (show CO M C L by bk)⟩
        obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h73'⟩ := (show PR E L M C by bk)
        have h73 : ¬(ME E L M C) := h73'.2.2.2.2.2.2.2.2.1
        exact h73 h72
      exact nc_of_not_co hf
    have h87 : NC C L D := by
      have hf : (CO C L D) → False := by
        intro h75
        have h77 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        have h81 : CO L E C := «lemma:collinear4» D L E C (by bk) (by bk) (by bk)
        have h84 : CO M C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
        have h85 : ME E L M C := ⟨C, (show NE E L by bk), (show NE M C by bk), (show CO E L C by bk), h84⟩
        obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h86'⟩ := (show PR E L M C by bk)
        have h86 : ¬(ME E L M C) := h86'.2.2.2.2.2.2.2.2.1
        exact h86 h85
      exact nc_of_not_co hf
    have h89 : CO C L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
    have h92 : CO C L P := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE C P L by bk))))))
    have h93 : SS D M C L := ⟨E, L, P, h89, h92, (show BE D L E by bk), (show BE M P E by bk), h87, h74⟩
    have h96 : RA C M B := «lemma:ray4» C B M (Or.inr (Or.inr ((show BE C M B by bk)))) (by bk)
    have h98 : CO C C L := Or.inl (show C = C by bk)
    have h99 : SS D B C L := «lemma:sameside2» D M C L C B h93 h98 h96
    have h101 : ¬(OS B C L D) := «lemma:samenotopposite» B D C L (by bk)
    have h111 : NC B C L := by
      have hf : (CO B C L) → False := by
        intro h102
        have h103 : CO B M C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
        have h106 : CO C M L := «lemma:collinear4» B C M L (by bk) h102 (by bk)
        have h108 : CO E L L := Or.inr (Or.inr (Or.inl (show L = L by bk)))
        have h109 : ME E L M C := ⟨L, (show NE E L by bk), (show NE M C by bk), h108, (show CO M C L by bk)⟩
        obtain ⟨v11_U, v12_V, v13_u, v14_v, v15_X, h110'⟩ := (show PR E L M C by bk)
        have h110 : ¬(ME E L M C) := h110'.2.2.2.2.2.2.2.2.1
        exact h110 h109
      exact nc_of_not_co hf
    have h112 : OS B C L D := («lemma:crossimpliesopposite» B D C L h67 h111).1
    exact h101 h112
  have h115 : CR B L D C := «lemma:crisscross» B C D L (by bk) h113
  obtain ⟨R, h116⟩ := id h115
  have h121 : CO b m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h125 : PR e l b c := «lemma:collinearparallel» e l m c b (by bk) (by bk) (by bk)
  have h127 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h130 : PR b c d l := «lemma:collinearparallel» b c e l d (by bk) h127 (by bk)
  have h179 : ¬(CR b d c l) := by
    intro h133
    have h140 : NC c l m := by
      have hf : (CO c l m) → False := by
        intro h134
        have h137 : CO e l l := Or.inr (Or.inr (Or.inl (show l = l by bk)))
        have h138 : ME e l m c := ⟨l, (show NE e l by bk), (show NE m c by bk), h137, (show CO m c l by bk)⟩
        obtain ⟨v16_U, v17_V, v18_u, v19_v, v20_X, h139'⟩ := (show PR e l m c by bk)
        have h139 : ¬(ME e l m c) := h139'.2.2.2.2.2.2.2.2.1
        exact h139 h138
      exact nc_of_not_co hf
    have h153 : NC c l d := by
      have hf : (CO c l d) → False := by
        intro h141
        have h143 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
        have h147 : CO l e c := «lemma:collinear4» d l e c (by bk) (by bk) (by bk)
        have h150 : CO m c c := Or.inr (Or.inr (Or.inl (show c = c by bk)))
        have h151 : ME e l m c := ⟨c, (show NE e l by bk), (show NE m c by bk), (show CO e l c by bk), h150⟩
        obtain ⟨v21_U, v22_V, v23_u, v24_v, v25_X, h152'⟩ := (show PR e l m c by bk)
        have h152 : ¬(ME e l m c) := h152'.2.2.2.2.2.2.2.2.1
        exact h152 h151
      exact nc_of_not_co hf
    have h155 : CO c l l := Or.inr (Or.inr (Or.inl (show l = l by bk)))
    have h158 : CO c l p := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((show BE c p l by bk))))))
    have h159 : SS d m c l := ⟨e, l, p, h155, h158, (show BE d l e by bk), (show BE m p e by bk), h153, h140⟩
    have h162 : RA c m b := «lemma:ray4» c b m (Or.inr (Or.inr ((show BE c m b by bk)))) (by bk)
    have h164 : CO c c l := Or.inl (show c = c by bk)
    have h165 : SS d b c l := «lemma:sameside2» d m c l c b h159 h164 h162
    have h167 : ¬(OS b c l d) := «lemma:samenotopposite» b d c l (by bk)
    have h177 : NC b c l := by
      have hf : (CO b c l) → False := by
        intro h168
        have h169 : CO b m c := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
        have h172 : CO c m l := «lemma:collinear4» b c m l (by bk) h168 (by bk)
        have h174 : CO e l l := Or.inr (Or.inr (Or.inl (show l = l by bk)))
        have h175 : ME e l m c := ⟨l, (show NE e l by bk), (show NE m c by bk), h174, (show CO m c l by bk)⟩
        obtain ⟨v26_U, v27_V, v28_u, v29_v, v30_X, h176'⟩ := (show PR e l m c by bk)
        have h176 : ¬(ME e l m c) := h176'.2.2.2.2.2.2.2.2.1
        exact h176 h175
      exact nc_of_not_co hf
    have h178 : OS b c l d := («lemma:crossimpliesopposite» b d c l h133 h177).1
    exact h167 h178
  have h181 : CR b l d c := «lemma:crisscross» b c d l (by bk) h179
  obtain ⟨r, h182⟩ := id h181
  have h185 : EF D B C L d b c l := «axiom:paste2» B M C b m c L l D d R r h3 h4 h37 h54 (by bk) (by bk) (by bk) (by bk)
  have h186 : EF D B C L b d l c := («axiom:EFpermutation» D B C L d b c l h185).2.2.2.1
  have h187 : EF b d l c D B C L := «axiom:EFsymmetric» D B C L b d l c h186
  have h188 : EF b d l c B D L C := («axiom:EFpermutation» b d l c D B C L h187).2.2.2.1
  have h189 : EF B D L C b d l c := «axiom:EFsymmetric» b d l c B D L C h188
  have h190 : ET E C L l e c := («axiom:ETpermutation» E C L e c l h50).2.2.2.2
  have h191 : ET l e c E C L := «axiom:ETsymmetric» E C L l e c h190
  have h192 : ET l e c L E C := («axiom:ETpermutation» l e c E C L h191).2.2.2.2
  have h193 : ET L E C l e c := «axiom:ETsymmetric» l e c L E C h192
  have h198 : CO E L D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h202 : PR B C D E := «lemma:collinearparallel» B C L E D (by bk) (by bk) (by bk)
  have h203 : PR M L C E := h9.2
  have h205 : TP C E M L := «lemma:paralleldef2B» C E M L (by bk)
  have h206 : SS M L C E := h205.2.2.2
  have h211 : RA C M B := «lemma:ray4» C B M (Or.inr (Or.inr ((show BE C M B by bk)))) (by bk)
  have h213 : CO C C E := Or.inl (show C = C by bk)
  have h214 : SS L B C E := «lemma:sameside2» L M C E C B (by bk) h213 h211
  have h217 : RA E L D := «lemma:ray4» E D L (Or.inr (Or.inr (h5))) (by bk)
  have h219 : CO C E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h220 : SS B D C E := «lemma:sameside2» B L C E E D (by bk) h219 h217
  have h231 : ¬(CR B D C E) := by
    intro h222
    have h228 : NC B C E := by
      have hf : (CO B C E) → False := by
        intro h223
        have h225 : CO D E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
        have h226 : ME B C D E := ⟨E, (show NE B C by bk), (show NE D E by bk), h223, h225⟩
        obtain ⟨v31_U, v32_V, v33_u, v34_v, v35_X, h227'⟩ := id h202
        have h227 : ¬(ME B C D E) := h227'.2.2.2.2.2.2.2.2.1
        exact h227 h226
      exact nc_of_not_co hf
    have h229 : OS B C E D := («lemma:crossimpliesopposite» B D C E h222 h228).1
    have h230 : ¬(OS B C E D) := «lemma:samenotopposite» B D C E h220
    exact h230 h229
  have h232 : CR B E D C := «lemma:crisscross» B C D E h202 h231
  obtain ⟨T, h233⟩ := id h232
  have h238 : CO e l d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))
  have h242 : PR b c d e := «lemma:collinearparallel» b c l e d (by bk) (by bk) (by bk)
  have h243 : PR m l c e := h10.2
  have h245 : TP c e m l := «lemma:paralleldef2B» c e m l (by bk)
  have h246 : SS m l c e := h245.2.2.2
  have h251 : RA c m b := «lemma:ray4» c b m (Or.inr (Or.inr ((show BE c m b by bk)))) (by bk)
  have h253 : CO c c e := Or.inl (show c = c by bk)
  have h254 : SS l b c e := «lemma:sameside2» l m c e c b (by bk) h253 h251
  have h257 : RA e l d := «lemma:ray4» e d l (Or.inr (Or.inr (h6))) (by bk)
  have h259 : CO c e e := Or.inr (Or.inr (Or.inl (show e = e by bk)))
  have h260 : SS b d c e := «lemma:sameside2» b l c e e d (by bk) h259 h257
  have h271 : ¬(CR b d c e) := by
    intro h262
    have h268 : NC b c e := by
      have hf : (CO b c e) → False := by
        intro h263
        have h265 : CO d e e := Or.inr (Or.inr (Or.inl (show e = e by bk)))
        have h266 : ME b c d e := ⟨e, (show NE b c by bk), (show NE d e by bk), h263, h265⟩
        obtain ⟨v36_U, v37_V, v38_u, v39_v, v40_X, h267'⟩ := id h242
        have h267 : ¬(ME b c d e) := h267'.2.2.2.2.2.2.2.2.1
        exact h267 h266
      exact nc_of_not_co hf
    have h269 : OS b c e d := («lemma:crossimpliesopposite» b d c e h262 h268).1
    have h270 : ¬(OS b c e d) := «lemma:samenotopposite» b d c e h260
    exact h270 h269
  have h272 : CR b e d c := «lemma:crisscross» b c d e h242 h271
  obtain ⟨t, h273⟩ := id h272
  have h276 : EF B D E C b d e c := «axiom:paste2» D L E d l e C c B b T t (by bk) (by bk) h193 h189 (by bk) (by bk) (by bk) (by bk)
  have h277 : EF B D E C b c e d := («axiom:EFpermutation» B D E C b d e c h276).2.2.2.2.2.2
  have h278 : EF b c e d B D E C := «axiom:EFsymmetric» B D E C b c e d h277
  have h279 : EF b c e d B C E D := («axiom:EFpermutation» b c e d B D E C h278).2.2.2.2.2.2
  have h280 : EF B C E D b c e d := «axiom:EFsymmetric» b c e d B C E D h279
  exact h280

end Euclid
