import EuclidAuto.Basic
import EuclidAuto.L_3_7b
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearbetween
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_planeseparation
import EuclidAuto.L_ray4
import EuclidAuto.Prop27
import EuclidAuto.Prop29
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30A» (A B E F C D G H K : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G H K) (h4 : BE A G B) (h5 : BE E H F) (h6 : BE C K D) (h7 : OS A G H F) (h8 : OS F H K C) :
    PR A B C D := by
  obtain ⟨P, h12⟩ := «lemma:extension» H G G H (by bk) (by bk)
  have h15 : BE P G K := «lemma:3.7b» P G H K (by bk) h3
  obtain ⟨M, h16⟩ := id h7
  obtain ⟨N, h17⟩ := id h8
  obtain ⟨v1_U, v2_V, v3_u, v4_v, v5_X, h19'⟩ := id h2
  have h19 : ¬(ME C D E F) := h19'.2.2.2.2.2.2.2.2.1
  obtain ⟨v6_X, h20'⟩ := id h7
  have h20 : NC G H A := h20'.2.2
  have h25 : EA A G H G H F := («proposition:29» A B E F G H P h1 h4 h5 (by bk) h7).1
  have h27 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h28 : RA G H K := «lemma:ray4» G K H (Or.inr (Or.inr (h3))) (by bk)
  have h31 : EA A G H A G K := «lemma:equalangleshelper» A G H A G H A K (by bk) h27 h28
  have h33 : EA A G K G H F := «lemma:equalanglestransitive» A G K A G H G H F (by bk) h25
  have h42 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H F by bk)))))
  have h44 : CO F H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h46 : NC E H K := «lemma:NChelper» F H K E H (by bk) (by bk) h44 (by bk)
  have h47 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H F by bk)))))
  have h48 : CO E H H := Or.inr (Or.inr (Or.inl (show H = H by bk)))
  have h51 : NC F H K := «lemma:NChelper» E H K F H h46 h47 h48 (by bk)
  have h55 : CO H K H := Or.inr (Or.inl (show H = H by bk))
  have h61 : CO C K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K D by bk)))))
  have h62 : CO E H F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE E H F by bk)))))
  have h67 : BE K N H := «lemma:collinearbetween» C K D E H F N h61 h62 (by bk) (by bk) (by bk) (by bk) (by bk) (by bk) (by bk)
  have h70 : NC H N F := «lemma:NChelper» H K F H N (by bk) h55 (by bk) (by bk)
  have h73 : CO F N C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE F N C by bk)))))
  have h75 : CO F N N := Or.inr (Or.inr (Or.inl (show N = N by bk)))
  have h77 : NC C N H := «lemma:NChelper» F N H C N (by bk) h73 h75 (by bk)
  have h80 : CO H N K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE H N K by bk)))))
  have h81 : CO H N H := Or.inr (Or.inl (show H = H by bk))
  have h83 : NC H K C := «lemma:NChelper» H N C H K (by bk) h81 h80 (by bk)
  have h85 : SS E C H K := ⟨F, H, N, h55, (show CO H K N by bk), (show BE E H F by bk), (show BE C N F by bk), (show NC H K E by bk), h83⟩
  have h87 : CO H K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h88 : OS C H K D := ⟨K, (show BE C K D by bk), h87, h83⟩
  have h89 : OS E H K D := «lemma:planeseparation» E C H K D h85 h88
  have h90 : EA G H F H K D := («proposition:29» E F C D H K G (by bk) (by bk) (by bk) (by bk) h89).2.1
  have h92 : CO C K D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C K D by bk)))))
  have h94 : CO C K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h97 : NC D K H := «lemma:NChelper» C K H D K (by bk) h92 h94 (by bk)
  have h101 : RA K D D := «lemma:ray4» K D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h104 : RA K H G := «lemma:ray4» K G H (Or.inr (Or.inr ((show BE K H G by bk)))) (by bk)
  have h105 : EA H K D G K D := «lemma:equalangleshelper» H K D H K D G D (by bk) h104 h101
  have h106 : EA G H F G K D := «lemma:equalanglestransitive» G H F H K D G K D h90 h105
  have h107 : EA A G K G K D := «lemma:equalanglestransitive» A G K G H F G K D h33 h106
  have h108 : CO G H K := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G H K by bk)))))
  have h110 : CO H M K := «lemma:collinear4» G H M K (by bk) h108 (by bk)
  have h114 : CO K M G := «lemma:collinear4» H K M G (by bk) (by bk) (by bk)
  have h118 : CO K N G := «lemma:collinear4» H K N G (by bk) (by bk) (by bk)
  have h122 : NC A G K := «lemma:equalanglesNC» A G H A G K h31
  have h126 : CO H K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h128 : NC G K C := «lemma:NChelper» H K C G K (by bk) (by bk) h126 (by bk)
  have h129 : SS A C G K := ⟨F, M, N, (show CO G K M by bk), (show CO G K N by bk), (show BE A M F by bk), (show BE C N F by bk), (show NC G K A by bk), h128⟩
  have h130 : CO G K K := Or.inr (Or.inr (Or.inl (show K = K by bk)))
  have h131 : OS C G K D := ⟨K, (show BE C K D by bk), h130, h128⟩
  have h132 : OS A G K D := «lemma:planeseparation» A C G K D h129 h131
  have h133 : PR A B C D := «proposition:27» A G B C K D h4 (by bk) h107 h132
  exact h133

end Euclid
