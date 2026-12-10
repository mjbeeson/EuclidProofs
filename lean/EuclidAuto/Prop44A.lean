import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_PGflip
import EuclidAuto.L_PGrotate
import EuclidAuto.L_Playfair
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_collinearparallel2
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_diagonalsmeet
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_parallelbetween
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_triangletoparallelogram
import EuclidAuto.Prop15
import EuclidAuto.Prop30
import EuclidAuto.Prop31
import EuclidAuto.Prop33B
import EuclidAuto.Prop34
import EuclidAuto.Prop43
import EuclidAuto.Prop43B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:44A» (B E F G J D N A : 𝕄) (h1 : PG B E F G) (h2 : EA E B G J D N) (h3 : BE A B E) :
    ∃ X Y, (PG A B X Y) ∧ (EA A B X J D N) ∧ (EF B E F G Y X B A) ∧ (BE G B X) := by
  have h4 : PG E F G B := «lemma:PGrotate» B E F G h1
  have h5 : PG F G B E := «lemma:PGrotate» E F G B h4
  have h6 : PG G B E F := «lemma:PGrotate» F G B E h5
  have h7 : PR G F B E := h6.2
  have h8 : NC G B E := («lemma:parallelNC» G F B E h7).2.1
  obtain ⟨q, h10⟩ := «lemma:extension» G B G B (by bk) (by bk)
  have h14 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h17 : CO E B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h19 : NC A B G := «lemma:NChelper» E B G A B (by bk) (by bk) h17 (by bk)
  have h20 : CO G B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G B q by bk)))))
  have h25 : CO G B G := Or.inr (Or.inl (show G = G by bk))
  have h26 : NC q G A := «lemma:NChelper» G B A q G (by bk) h20 h25 (by bk)
  obtain ⟨H, h, T, h28⟩ := «proposition:31» G B q A (by bk) (by bk)
  have h35 : CO G B q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G B q by bk)))))
  have h38 : PR H h B G := «lemma:collinearparallel» H h q G B (by bk) (by bk) (by bk)
  have h42 : CO H A h := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H A h by bk)))))
  have h46 : PR G B A H := «lemma:collinearparallel» G B h H A (by bk) (by bk) (by bk)
  have h49 : EE H A G B := «lemma:congruencetransitive» H A B q G B (by bk) (by bk)
  have h51 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h52 : CO A T B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A T B by bk)))))
  have h54 : NC B H A := («lemma:parallelNC» G B H A (by bk)).2.2.1
  have h56 : NC H A B := («lemma:parallelNC» H A G B (by bk)).2.2.2
  have h59 : SS H G A B := ⟨q, T, B, (show CO A B T by bk), h51, (show BE H T q by bk), (show BE G B q by bk), (show NC A B H by bk), h19⟩
  have h60 : (PR H G A B) ∧ (EE H G A B) := «proposition:33B» H A G B (by bk) h49 h59
  have h65 : (PR G B E F) ∧ (PR G F B E) := (show PG G B E F by bk)
  have h69 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h71 : PR G F A B := «lemma:collinearparallel» G F E B A (by bk) (by bk) (by bk)
  have h73 : CO G H F := «lemma:Playfair» A B G H F (by bk) (by bk)
  have h77 : PG H A B G := ⟨(show PR H A B G by bk), (show PR H G A B by bk)⟩
  obtain ⟨j, h78⟩ := «lemma:diagonalsmeet» H A B G h77
  obtain ⟨k, h82⟩ := «lemma:diagonalsmeet» G B E F (by bk)
  have h91 : CO F E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h92 : CO G B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h93 : CO H A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h94 : NC F E B := («lemma:parallelNC» G F E B (by bk)).2.2.1
  have h97 : NC H A G := («lemma:parallelNC» H A G B (by bk)).1
  have h99 : PR H A F E := «proposition:30» H A G B F E A B E (by bk) (by bk) h3 h93 h92 h91 (by bk) (by bk) (by bk)
  have h101 : EE G B F E := («proposition:34» G B E F (by bk)).2.1
  have h102 : EE H A F E := «lemma:congruencetransitive» H A G B F E (by bk) h101
  have h105 : PR G F B E := (show PG G B E F by bk).2
  have h106 : PR H G A B := (show PG H A B G by bk).2
  have h109 : TP B E G F := «lemma:paralleldef2B» B E G F (by bk)
  have h110 : TP A B H G := «lemma:paralleldef2B» A B H G (by bk)
  have h111 : SS G F B E := h109.2.2.2
  have h112 : SS H G A B := h110.2.2.2
  have h113 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h115 : SS H G A E := «lemma:samesidecollinear» H G A B E h112 h113 (by bk)
  have h116 : SS G F E B := «lemma:samesideflip» G F B E h111
  have h119 : SS G F E A := «lemma:samesidecollinear» G F E B A h116 (by bk) (by bk)
  have h120 : SS G F A E := «lemma:samesideflip» G F E A h119
  have h121 : SS H F A E := «lemma:samesidetransitive» H G A E F h115 h120
  have h123 : PR H F A E := («proposition:33B» H A F E h99 h102 h121).1
  have h125 : PG H A E F := ⟨(show PR H A E F by bk), h123⟩
  have h126 : NC H F E := («lemma:parallelNC» H A F E h99).2.1
  obtain ⟨t, h128⟩ := «lemma:diagonalsbisect» H A E F h125
  have h131 : (BE H t E) ∧ (EE H t t E) := (show MI H t E by bk)
  have h133 : (BE A t F) ∧ (EE A t t F) := (show MI A t F by bk)
  obtain ⟨K, h142⟩ := «postulate:Euclid5» A t F H E B (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h144 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F E K by bk)))))
  have h148 : PR H A K F := «lemma:collinearparallel» H A E F K (by bk) (by bk) (by bk)
  have h153 : CO A H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  obtain ⟨L, h154⟩ := «lemma:triangletoparallelogram» F K A H H (by bk) h153
  have h157 : PR H L K F := (show PG H L K F by bk).1
  have h158 : NC L K F := («lemma:parallelNC» H L K F h157).2.2.1
  have h162 : PR G B E F := (show PG G B E F by bk).1
  have h164 : CO F E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h165 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F E K by bk)))))
  have h167 : PR G B E K := «lemma:collinearparallel2» G B F E E K (by bk) h164 h165 (by bk)
  have h169 : CO G B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  obtain ⟨M, h170⟩ := «lemma:triangletoparallelogram» E K G B B (by bk) h169
  have h173 : PG L K F H := «lemma:PGrotate» H L K F (by bk)
  have h174 : PG K L H F := «lemma:PGflip» L K F H h173
  have h175 : PG L H F K := «lemma:PGrotate» K L H F h174
  have h176 : PG H F K L := «lemma:PGrotate» L H F K h175
  have h180 : PG A H G B := «lemma:PGflip» H A B G (by bk)
  have h181 : PR A H G B := h180.1
  have h187 : PR B E M K := (show PG B M K E by bk).2
  have h191 : PR G F B E := (show PG G B E F by bk).2
  have h192 : NC E M K := («lemma:parallelNC» B E M K h187).2.2.1
  have h193 : NC B E K := («lemma:parallelNC» G B E K h167).2.2.1
  have h194 : NC G F B := («lemma:parallelNC» G F B E h191).1
  have h198 : CO M K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h199 : CO B E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h200 : CO G F F := Or.inr (Or.inr (Or.inl (show F = F by bk)))
  have h204 : PR M K G F := «proposition:30» M K B E G F K E F (by bk) (by bk) (by bk) h198 h199 h200 (by bk) (by bk) (by bk)
  have h208 : PR H F L K := (show PG H L K F by bk).2
  have h212 : PR K L G F := «lemma:collinearparallel» K L H F G (by bk) (by bk) (by bk)
  have h215 : CO K M L := «lemma:Playfair» F G K M L (by bk) (by bk)
  have h217 : PR B E M K := (show PG B M K E by bk).2
  have h219 : PR B E L K := «lemma:collinearparallel» B E M K L h217 (by bk) (by bk)
  have h222 : CO A B E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A B E by bk)))))
  have h224 : PR L K A B := «lemma:collinearparallel» L K E B A (by bk) (by bk) (by bk)
  have h229 : BE L A H := «lemma:parallelbetween» K B H A L (by bk) (by bk) (by bk)
  have h233 : NC B M K := («lemma:parallelNC» B E M K h217).2.1
  have h235 : PR H A M B := «lemma:collinearparallel» H A G B M (by bk) (by bk) (by bk)
  have h240 : PR H L K F := (show PG H L K F by bk).1
  have h241 : NC H L K := («lemma:parallelNC» H L K F h240).1
  have h243 : PR M B L H := «lemma:collinearparallel» M B A H L (by bk) (by bk) (by bk)
  have h246 : BE L M K := «lemma:parallelbetween» H B K M L (by bk) (by bk) (by bk)
  have h248 : PR G B E F := (show PG G B E F by bk).1
  have h249 : CO F E K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F E K by bk)))))
  have h253 : PR G B K F := «lemma:collinearparallel» G B E F K h248 (by bk) (by bk)
  have h255 : BE F G H := «lemma:parallelbetween» K B H G F (by bk) h253 (by bk)
  have h258 : PG A B G H := «lemma:PGrotate» H A B G (by bk)
  have h259 : PG B G H A := «lemma:PGrotate» A B G H h258
  have h260 : PG G H A B := «lemma:PGrotate» B G H A h259
  have h261 : PG M K E B := «lemma:PGrotate» B M K E (by bk)
  have h262 : PG K E B M := «lemma:PGrotate» M K E B h261
  have h263 : PG E B M K := «lemma:PGrotate» K E B M h262
  have h264 : EF B E F G L M B A := «proposition:43» H F K L A G M E B h176 (by bk) (by bk) h246 (by bk) (by bk) h260 h263
  have h269 : PG A H G B := «lemma:PGflip» H A B G (by bk)
  have h270 : PG M B E K := «lemma:PGflip» B M K E (by bk)
  have h271 : PG A B M L := «proposition:43B» H L K F G A E M B (by bk) (by bk) (by bk) (by bk) (by bk) h269 h270
  have h280 : PR H F L K := (show PG H L K F by bk).2
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h281'⟩ := id h280
  have h281 : ¬(ME H F L K) := h281'.2.2.2.2.2.2.2.2.1
  have h284 : BE G B M := «lemma:collinearbetween» H G F L M K B (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) h281 (by bk) (by bk)
  have h285 : EA A B M G B E := («proposition:15» G B M A E h284 (by bk) (by bk)).2
  have h287 : EA A B M E B G := «lemma:equalanglestransitive» A B M G B E E B G h285 (by bk)
  have h288 : EA A B M J D N := «lemma:equalanglestransitive» A B M E B G J D N h287 (by bk)
  exact ⟨M, L, (show (PG A B M L) ∧ (EA A B M J D N) ∧ (EF B E F G L M B A) ∧ (BE G B M) by bk)⟩

end Euclid
