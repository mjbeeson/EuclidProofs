import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition2
import EuclidAuto.L_anglesumNC
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_sumofequalsisdouble
import EuclidAuto.L_sumsofdoubles
import EuclidAuto.Prop05
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.20A» (A E C B H : 𝕄) (h1 : NE A E) (h2 : EE E A E C) (h3 : EE E A E B) (h4 : NE C B) (h5 : NE A B) (h6 : NC A B C) (h7 : NC E A B) (h8 : NC E A C) (h9 : BE A E H) (h10 : BE B H C) :
    DA B E C B A C := by
  obtain ⟨F, h11⟩ := «lemma:extension» A E A E h1 h1
  have h18 : TR B A E := (show NC B A E by bk)
  have h19 : TR E A B := h7
  have h20 : IS E A B := ⟨h19, h3⟩
  have h21 : EA E A B E B A := «proposition:05» E A B h20
  have h23 : AS E B A B A E B E F := «proposition:32» B A E F h18 (by bk)
  have h26 : EA E B A B A E := «lemma:equalanglestransitive» E B A E A B B A E (by bk) (by bk)
  have h27 : DA B E F E B A := «lemma:sumofequalsisdouble» E B A B A E B E F h26 h23
  have h32 : TR C A E := (show NC C A E by bk)
  have h33 : TR E A C := h8
  have h34 : IS E A C := ⟨h33, h2⟩
  have h35 : EA E A C E C A := «proposition:05» E A C h34
  have h36 : AS E C A C A E C E F := «proposition:32» C A E F h32 (by bk)
  have h39 : EA E C A C A E := «lemma:equalanglestransitive» E C A E A C C A E (by bk) (by bk)
  have h40 : DA C E F E C A := «lemma:sumofequalsisdouble» E C A C A E C E F h39 h36
  have h46 : RA E B B := «lemma:ray4» E B B (Or.inr (Or.inl (show B = B by bk))) (by bk)
  have h49 : RA E C C := «lemma:ray4» E C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h52 : RA E F H := ⟨A, (show BE A E H by bk), (show BE A E F by bk)⟩
  have h53 : NC B E F := «lemma:anglesumNC» E B A B A E B E F h23
  have h55 : EA B E F B E H := «lemma:equalangleshelper» B E F B E F B H (by bk) h46 h52
  have h56 : NC C E F := «lemma:anglesumNC» E C A C A E C E F h36
  have h59 : EA F E C H E C := «lemma:equalangleshelper» F E C F E C H C (by bk) h52 h49
  have h62 : AS B E F F E C B E C := ⟨H, h55, h59, (show BE B H C by bk)⟩
  have h66 : AS E B A B A E F E B := «lemma:angleaddition2» E B A B A E B E F F E B (by bk) (by bk)
  have h69 : EA E B A B A E := «lemma:equalanglestransitive» E B A E A B B A E (by bk) (by bk)
  have h72 : CO A E F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E F by bk)))))
  have h75 : CO F E F := Or.inr (Or.inl (show F = F by bk))
  have h78 : NC F A B := «lemma:NChelper» F E B F A (by bk) h75 (by bk) (by bk)
  have h81 : RA A F E := «lemma:ray4» A E F (Or.inl (show BE A E F by bk)) (by bk)
  have h83 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h5
  have h84 : EA F A B E A B := «lemma:equalangleshelper» F A B F A B E B (by bk) h81 h83
  have h85 : EA F A B B A E := «lemma:equalanglestransitive» F A B E A B B A E h84 (by bk)
  have h90 : AS E B A F A B B E F := «lemma:anglesumrespectscongruence» E B A B A E B E F E B A F A B (by bk) (by bk) (by bk)
  have h93 : AS E B A F A B F E B := «lemma:angleaddition2» E B A F A B B E F F E B h90 (by bk)
  have h94 : AS F A B E B A F E B := («lemma:anglesumcommutative» E B A F A B B E F h90).1
  have h99 : EA F A B E B A := «lemma:equalanglestransitive» F A B E A B E B A h84 (by bk)
  have h100 : DA F E B F A B := «lemma:sumofequalsisdouble» F A B E B A F E B h99 h94
  have h102 : NC F A C := «lemma:NChelper» F E C F A (by bk) h75 (by bk) (by bk)
  have h106 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h107 : EA F A C E A C := «lemma:equalangleshelper» F A C F A C E C (by bk) h81 h106
  have h108 : EA F A C C A E := «lemma:equalanglestransitive» F A C E A C C A E h107 (by bk)
  have h113 : AS E C A F A C C E F := «lemma:anglesumrespectscongruence» E C A C A E C E F E C A F A C (by bk) (by bk) (by bk)
  have h116 : AS E C A F A C F E C := «lemma:angleaddition2» E C A F A C C E F F E C h113 (by bk)
  have h117 : AS F A C E C A F E C := («lemma:anglesumcommutative» E C A F A C C E F h113).1
  have h122 : EA F A C E C A := «lemma:equalanglestransitive» F A C E A C E C A h107 (by bk)
  have h123 : DA F E C F A C := «lemma:sumofequalsisdouble» F A C E C A F E C h122 h117
  have h125 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h5
  have h129 : RA A E H := «lemma:ray4» A H E (Or.inr (Or.inr ((show BE A E H by bk)))) (by bk)
  have h131 : RA A E F := «lemma:ray4» A F E (Or.inr (Or.inr ((show BE A E F by bk)))) (by bk)
  have h132 : RA A F H := «lemma:ray3» A E F H h131 h129
  have h135 : EA C A F C A H := «lemma:equalangleshelper» C A F C A F C H (by bk) h106 h132
  have h136 : RA A C C := «lemma:ray4» A C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h137 : EA F A C H A C := «lemma:equalangleshelper» F A C E A C H C h107 h129 h136
  have h140 : RA A H F := «lemma:ray5» A F H h132
  have h143 : EA B A F B A H := «lemma:equalangleshelper» B A F B A F B H (by bk) (by bk) h132
  have h144 : AS B A F F A C B A C := ⟨H, h143, h137, (show BE B H C by bk)⟩
  have h146 : DA B E C B A C := «lemma:sumsofdoubles» F E B A C H h100 h123 h62 h144 (by bk) (by bk) (by bk)
  exact h146

end Euclid
