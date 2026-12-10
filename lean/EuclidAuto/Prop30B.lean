import EuclidAuto.Basic
import EuclidAuto.L_3_5b
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.Prop28A
import EuclidAuto.Prop29
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:30B» (A B E F C D G K H : 𝕄) (h1 : PR A B E F) (h2 : PR C D E F) (h3 : BE G K H) (h4 : BE A G B) (h5 : BE E H F) (h6 : BE C K D) (h7 : OS A G H F) (h8 : OS C K H F) :
    PR A B C D := by
  obtain ⟨P, h13⟩ := «lemma:extension» H G G H (by bk) (by bk)
  have h16 : EA A G H G H F := («proposition:29» A B E F G H P h1 h4 h5 (by bk) h7).1
  have h17 : BE P K H := «lemma:3.5b» P G H K (by bk) h3
  have h18 : EA C K H K H F := («proposition:29» C D E F K H P h2 h6 h5 h17 h8).1
  have h20 : RA H K G := «lemma:ray4» H G K (Or.inr (Or.inr ((show BE H K G by bk)))) (by bk)
  have h21 : RA H G K := «lemma:ray5» H K G h20
  have h24 : RA H F F := «lemma:ray4» H F F (Or.inr (Or.inl (show F = F by bk))) (by bk)
  have h25 : EA A G H K H F := «lemma:equalangleshelper» A G H G H F K F h16 h21 h24
  have h27 : EA C K H A G H := «lemma:equalanglestransitive» C K H K H F A G H h18 (by bk)
  have h29 : RA G H K := «lemma:ray4» G K H (Or.inl h3) (by bk)
  have h33 : RA G A A := «lemma:ray4» G A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h34 : EA C K H A G K := «lemma:equalangleshelper» C K H A G H A K h27 h33 h29
  have h35 : EA H K C K G A := «lemma:equalanglesflip» C K H A G K h34
  obtain ⟨M, h38⟩ := (show OS A G H F by bk)
  obtain ⟨m, h39⟩ := (show OS C K H F by bk)
  have h45 : CO G K H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h49 : CO G K M := «lemma:collinear4» H G K M (by bk) (by bk) (by bk)
  have h54 : CO K m G := «lemma:collinear4» H K m G (by bk) (by bk) (by bk)
  have h58 : CO G H G := Or.inr (Or.inl (show G = G by bk))
  have h60 : NC G K A := «lemma:NChelper» G H A G K (by bk) h58 (by bk) (by bk)
  have h65 : CO K H K := Or.inr (Or.inl (show K = K by bk))
  have h68 : NC K G C := «lemma:NChelper» K H C K G (by bk) h65 (by bk) (by bk)
  have h70 : SS A C K G := ⟨F, M, m, (show CO K G M by bk), (show CO K G m by bk), (show BE A M F by bk), (show BE C m F by bk), (show NC K G A by bk), h68⟩
  have h76 : PR D C B A := «proposition:28A» D K C B G A H (by bk) (by bk) (by bk) (by bk) (by bk)
  exact (show PR A B C D by bk)

end Euclid
