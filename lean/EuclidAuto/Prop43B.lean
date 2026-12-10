import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_extension
import EuclidAuto.L_parallelNC
import EuclidAuto.L_paralleldef2B
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_sameside2
import EuclidAuto.L_samesidecollinear
import EuclidAuto.L_samesideflip
import EuclidAuto.L_samesidetransitive
import EuclidAuto.L_supplements2
import EuclidAuto.Prop28D
import EuclidAuto.Prop29C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:43B» (A B C D H E F G K : 𝕄) (h1 : PG A B C D) (h2 : BE A H D) (h3 : BE A E B) (h4 : BE D F C) (h5 : BE B G C) (h6 : PG E A H K) (h7 : PG G K F C) :
    PG E K G B := by
  have h8 : PR A D B C := h1.2
  have h9 : PR A B C D := h1.1
  have h10 : PR E A H K := h6.1
  have h11 : PR E K A H := h6.2
  have h12 : PR G K F C := h7.1
  have h15 : PR G C K F := h7.2
  have h19 : TP A B C D := «lemma:paralleldef2B» A B C D h9
  have h20 : TP E A H K := «lemma:paralleldef2B» E A H K h10
  have h21 : TP G C K F := «lemma:paralleldef2B» G C K F h15
  have h22 : TP B C A D := «lemma:paralleldef2B» B C A D (by bk)
  have h23 : SS A D B C := h22.2.2.2
  have h24 : SS A D C B := «lemma:samesideflip» A D B C h23
  have h26 : SS C D A B := h19.2.2.2
  have h27 : SS H K E A := h20.2.2.2
  have h28 : SS K F G C := h21.2.2.2
  obtain ⟨e, h34⟩ := «lemma:extension» B A B A (by bk) (by bk)
  have h39 : RT D A B A B C := («proposition:29C» A D B C e (by bk) (by bk) (by bk)).2
  have h41 : BE E A e := «lemma:3.6a» B E A e (by bk) (by bk)
  have h45 : RT H A E A E K := («proposition:29C» A H E K e (by bk) (by bk) (by bk)).2
  have h46 : RA A E B := «lemma:ray4» A B E (Or.inr (Or.inr (h3))) (by bk)
  have h47 : RA A H D := «lemma:ray4» A D H (Or.inr (Or.inr (h2))) (by bk)
  have h48 : NC A H E := («lemma:parallelNC» A H E K (by bk)).1
  have h51 : EA E A H B A D := «lemma:equalangleshelper» E A H E A H B D (by bk) h46 h47
  have h52 : EA H A E D A B := «lemma:equalanglesflip» E A H B A D h51
  have h53 : EA A E K A B C := («lemma:supplements2» H A E A E K D A B A B C h45 h52 h39).1
  have h55 : SS C D B A := «lemma:samesideflip» C D A B (by bk)
  have h56 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h60 : SS C D B E := «lemma:samesidecollinear» C D B A E h55 (by bk) (by bk)
  have h61 : RA A H D := «lemma:ray4» A D H (Or.inr (Or.inr (h2))) (by bk)
  have h62 : RA A D H := «lemma:ray5» A H D h61
  have h63 : SS C H B E := «lemma:sameside2» C D B E A H h60 (by bk) h62
  have h66 : SS H K E B := «lemma:samesidecollinear» H K E A B (by bk) (by bk) (by bk)
  have h67 : SS H K B E := «lemma:samesideflip» H K E B h66
  have h68 : SS C K B E := «lemma:samesidetransitive» C H B E K h63 h67
  have h70 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) (by bk)
  have h71 : RA B C G := «lemma:ray5» B G C h70
  have h73 : CO B B E := Or.inl (show B = B by bk)
  have h74 : SS K G B E := «lemma:sameside2» K C B E B G (by bk) h73 h71
  have h75 : SS K G E B := «lemma:samesideflip» K G B E h74
  have h76 : RA B E A := «lemma:ray4» B A E (Or.inr (Or.inr ((show BE B E A by bk)))) (by bk)
  have h77 : RA B A E := «lemma:ray5» B E A h76
  have h78 : EA A E K E B G := «lemma:equalangleshelper» A E K A B C E G h53 h77 h71
  have h79 : PR E K B G := «proposition:28D» A E B K G h3 h78 h75
  obtain ⟨c, h83⟩ := «lemma:extension» B C B C (by bk) (by bk)
  have h87 : RT D C B C B A := («proposition:29C» C D B A c (by bk) (by bk) (by bk)).2
  have h90 : SS K F C G := «lemma:samesideflip» K F G C (by bk)
  have h93 : BE c C G := «axiom:innertransitivity» c C B G (by bk) (by bk)
  have h94 : RT F C G C G K := («proposition:29C» C F G K c (by bk) (by bk) h93).2
  have h95 : NC D B C := («lemma:parallelNC» A D B C (by bk)).2.2.1
  have h100 : RA C F D := «lemma:ray4» C D F (Or.inr (Or.inr ((show BE C F D by bk)))) (by bk)
  have h101 : RA C D F := «lemma:ray5» C F D h100
  have h104 : RA C G B := «lemma:ray4» C B G (Or.inr (Or.inr ((show BE C G B by bk)))) (by bk)
  have h105 : RA C B G := «lemma:ray5» C G B h104
  have h106 : EA D C B F C G := «lemma:equalangleshelper» D C B D C B F G (by bk) h101 h105
  have h107 : EA C B A C G K := («lemma:supplements2» D C B C B A F C G C G K h87 h106 h94).1
  have h110 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h112 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) (by bk)
  have h113 : RA B C G := «lemma:ray5» B G C h112
  have h114 : EA C G K G B A := «lemma:equalangleshelper» C G K C B A G A (by bk) h113 h110
  have h115 : CO B G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h120 : RA C F D := «lemma:ray4» C D F (Or.inr (Or.inr ((show BE C F D by bk)))) (by bk)
  have h121 : RA C D F := «lemma:ray5» C F D h120
  have h123 : CO B C C := Or.inr (Or.inr (Or.inl (show C = C by bk)))
  have h124 : SS A F B C := «lemma:sameside2» A D B C C F (by bk) h123 h121
  have h126 : TP G C K F := «lemma:paralleldef2B» G C K F (by bk)
  have h127 : SS K F G C := h126.2.2.2
  have h130 : SS K F C G := «lemma:samesideflip» K F G C h127
  have h131 : SS K F C B := «lemma:samesidecollinear» K F C G B h130 (by bk) (by bk)
  have h132 : SS K F B C := «lemma:samesideflip» K F C B h131
  have h134 : SS A K B C := «lemma:samesidetransitive» A F B C K h124 (by bk)
  have h138 : SS K A B G := «lemma:samesidecollinear» K A B C G (by bk) (by bk) (by bk)
  have h139 : SS K A G B := «lemma:samesideflip» K A B G h138
  have h140 : PR G K B A := «proposition:28D» C G B K A (by bk) h114 h139
  have h143 : PR G K E B := «lemma:collinearparallel» G K A B E (by bk) (by bk) (by bk)
  have h146 : PG E K G B := ⟨(show PR E K G B by bk), (show PR E B K G by bk)⟩
  exact h146

end Euclid
