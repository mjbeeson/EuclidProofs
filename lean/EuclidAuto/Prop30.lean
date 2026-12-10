import EuclidAuto.Basic
import EuclidAuto.L_30helper
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_crossimpliesopposite
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_planeseparation
import EuclidAuto.Prop30A
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30» (A B E F C D G H K : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G H K) (h4 : CO A B G) (h5 : CO E F H) (h6 : CO C D K) (h7 : NE A G) (h8 : NE E H) (h9 : NE C K) :
    PR A B C D := by
  obtain ⟨b, h10⟩ := «lemma:extension» A G A G h7 h7
  obtain ⟨f, h11⟩ := «lemma:extension» E H E H h8 h8
  obtain ⟨d, h12⟩ := «lemma:extension» C K C K h9 h9
  have h16 : NC C D E := («lemma:parallelNC» C D E F h2).1
  have h18 : CO A G b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G b by bk)))))
  have h22 : CO A b B := «lemma:collinear4» G A b B (by bk) (by bk) (by bk)
  have h28 : PR E F b A := «lemma:collinearparallel» E F B A b (by bk) (by bk) (by bk)
  have h31 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H f by bk)))))
  have h35 : CO E f F := «lemma:collinear4» H E f F (by bk) (by bk) (by bk)
  have h40 : PR A b f E := «lemma:collinearparallel» A b F E f (by bk) (by bk) (by bk)
  have h42 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K d by bk)))))
  have h46 : CO C d D := «lemma:collinear4» K C d D (by bk) (by bk) (by bk)
  have h52 : PR E F d C := «lemma:collinearparallel» E F D C d (by bk) (by bk) (by bk)
  have h56 : PR C d f E := «lemma:collinearparallel» C d F E f (by bk) (by bk) (by bk)
  have h59 : CO E H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h66 : PR A b H E := «lemma:collinearparallel» A b f E H (by bk) (by bk) (by bk)
  have h70 : PR E H G A := «lemma:collinearparallel» E H b A G (by bk) (by bk) (by bk)
  have h76 : PR C d H E := «lemma:collinearparallel» C d f E H (by bk) (by bk) (by bk)
  have h79 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K d by bk)))))
  have h83 : PR H E K C := «lemma:collinearparallel» H E d C K (by bk) (by bk) (by bk)
  have h85 : TP E H C K := «lemma:paralleldef2B» E H C K (by bk)
  have h86 : SS C K E H := h85.2.2.2
  have h87 : NC E H K := («lemma:parallelNC» E H C K (by bk)).2.2.2
  have h89 : OS K E H G := ⟨H, (show BE K H G by bk), h59, h87⟩
  have h90 : OS C E H G := «lemma:planeseparation» C K E H G h86 h89
  obtain ⟨Q, h91⟩ := id h90
  have h96 : TP E f C d := «lemma:paralleldef2B» E f C d (by bk)
  have h97 : SS C d E f := h96.2.2.2
  have h99 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H f by bk)))))
  have h102 : CO E f Q := «lemma:collinear4» H E f Q (by bk) (by bk) (by bk)
  have h103 : NC C E f := («lemma:parallelNC» C d E f (by bk)).2.1
  have h105 : OS C E f G := ⟨Q, (show BE C Q G by bk), h102, (show NC E f C by bk)⟩
  have h106 : OS d E f G := «lemma:planeseparation» d C E f G (by bk) h105
  obtain ⟨P, h107⟩ := id h106
  have h114 : (CR A f G H) ∨ (CR A E G H) := by
    have hf : (¬((CR A f G H) ∨ (CR A E G H))) → False := by
      intro h109
      have h110 : (¬(CR A f G H)) ∧ (¬(CR A E G H)) := ⟨fun h => h109 (Or.inl h), fun h => h109 (Or.inr (h))⟩
      have h113 : CR A E G H := «lemma:30helper» A b E f G H (by bk) (by bk) (by bk) (by bk)
      exact (show ¬(CR A E G H) by bk) h113
    exact Classical.byContradiction hf
  have h120 : (CR C f K H) ∨ (CR C E K H) := by
    have hf : (¬((CR C f K H) ∨ (CR C E K H))) → False := by
      intro h115
      have h116 : (¬(CR C f K H)) ∧ (¬(CR C E K H)) := ⟨fun h => h115 (Or.inl h), fun h => h115 (Or.inr (h))⟩
      have h119 : CR C E K H := «lemma:30helper» C d E f K H (by bk) (by bk) (by bk) (by bk)
      exact (show ¬(CR C E K H) by bk) h119
    exact Classical.byContradiction hf
  have h126 : PR A B H E := «lemma:collinearparallel» A B F E H (by bk) (by bk) (by bk)
  have h130 : PR E H G A := «lemma:collinearparallel» E H B A G (by bk) (by bk) (by bk)
  have h133 : NC A G H := («lemma:parallelNC» A G E H (by bk)).2.2.2
  have h135 : PR C D H E := «lemma:collinearparallel» C D F E H (by bk) (by bk) (by bk)
  have h140 : PR E H K C := «lemma:collinearparallel» E H D C K (by bk) (by bk) (by bk)
  have h143 : NC C K H := («lemma:parallelNC» C K E H (by bk)).2.2.2
  have h145 : NC E H K := («lemma:parallelNC» E H K C h140).1
  have h146 : CO E H f := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H f by bk)))))
  have h150 : CO E H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h151 : NC f H K := «lemma:NChelper» E H K f H h145 h146 h150 (by bk)
  have h153 : CO K H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h273 : PR A b C d := by
    rcases h114 with h155 | h209
    · have h156 : OS A G H f := («lemma:crossimpliesopposite» A f G H h155 h133).1
      have h207 : PR A b C d := by
        rcases h120 with h158 | h162
        · have h159 : OS f H K C := («lemma:crossimpliesopposite» C f K H h158 h143).2.2.2
          have h160 : PR A b C d := «proposition:30A» A b E f C d G H K (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h156 h159
          exact h160
        · obtain ⟨M, h163⟩ := id h162
          have h166 : CO K M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K M H by bk)))))
          have h170 : SS f C K H := ⟨E, H, M, h153, (show CO K H M by bk), (show BE f H E by bk), (show BE C M E by bk), (show NC K H f by bk), (show NC K H C by bk)⟩
          have h172 : CO K H K := Or.inr (Or.inl (show K = K by bk))
          have h174 : OS C K H d := ⟨K, (show BE C K d by bk), h172, (show NC K H C by bk)⟩
          have h175 : OS f K H d := «lemma:planeseparation» f C K H d h170 h174
          obtain ⟨m, h176⟩ := id h175
          obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h180'⟩ := (show PR f E C d by bk)
          have h180 : ¬(ME f E C d) := h180'.2.2.2.2.2.2.2.2.1
          have h188 : BE H m K := «lemma:collinearbetween» f H E C K d m (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h180 (by bk) (by bk)
          have h192 : CR d f K H := ⟨m, (show BE d m f by bk), (show BE K m H by bk)⟩
          have h194 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K d by bk)))))
          have h196 : CO C K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
          have h197 : NC d K H := «lemma:NChelper» C K H d K (by bk) h194 h196 (by bk)
          have h198 : OS d H K f := («lemma:crossimpliesopposite» d f K H h192 h197).2.1
          have h202 : OS f H K d := «lemma:oppositesidesymmetric» d H K f h198
          have h204 : PR A b d C := «proposition:30A» A b E f d C G H K (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h202
          exact (show PR A b C d by bk)
      exact h207
    · have h271 : PR A b C d := by
        rcases h120 with h211 | h261
        · obtain ⟨M, h212⟩ := id h211
          have h215 : CO K M H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE K M H by bk)))))
          have h221 : SS E C K H := ⟨f, H, M, h153, (show CO K H M by bk), (show BE E H f by bk), (show BE C M f by bk), (show NC K H E by bk), (show NC K H C by bk)⟩
          have h223 : CO K H K := Or.inr (Or.inl (show K = K by bk))
          have h225 : OS C K H d := ⟨K, (show BE C K d by bk), h223, (show NC K H C by bk)⟩
          have h226 : OS E K H d := «lemma:planeseparation» E C K H d h221 h225
          obtain ⟨m, h227⟩ := id h226
          obtain ⟨v6_U, v7_V, v8_u, v9_v, v10_X, h231'⟩ := (show PR E f C d by bk)
          have h231 : ¬(ME E f C d) := h231'.2.2.2.2.2.2.2.2.1
          have h239 : BE H m K := «lemma:collinearbetween» E H f C K d m (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h231 (by bk) (by bk)
          have h243 : CR d E K H := ⟨m, (show BE d m E by bk), (show BE K m H by bk)⟩
          have h245 : CO C K d := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K d by bk)))))
          have h247 : CO C K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
          have h248 : NC d K H := «lemma:NChelper» C K H d K (by bk) h245 h247 (by bk)
          have h249 : OS d H K E := («lemma:crossimpliesopposite» d E K H h243 h248).2.1
          have h252 : OS E H K d := «lemma:oppositesidesymmetric» d H K E h249
          have h253 : OS A G H E := («lemma:crossimpliesopposite» A E G H h209 h133).1
          have h258 : PR A b d C := «proposition:30A» A b f E d C G H K (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h253 h252
          exact (show PR A b C d by bk)
        · have h262 : OS C H K E := («lemma:crossimpliesopposite» C E K H h261 h143).2.1
          have h263 : OS E H K C := «lemma:oppositesidesymmetric» C H K E h262
          have h264 : OS A G H E := («lemma:crossimpliesopposite» A E G H h209 h133).1
          have h269 : PR A b C d := «proposition:30A» A b f E C d G H K (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h264 h263
          exact h269
      exact h271
  have h277 : PR A b D C := «lemma:collinearparallel» A b d C D (by bk) (by bk) (by bk)
  have h282 : NC A B E := («lemma:parallelNC» A B E H (by bk)).1
  have h284 : PR C D B A := «lemma:collinearparallel» C D b A B (by bk) (by bk) (by bk)
  exact (show PR A B C D by bk)

end Euclid
