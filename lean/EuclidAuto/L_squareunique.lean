import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_betweennesspreserved
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_diagonalsbisect
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_layoffunique
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squareparallelogram
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareunique» (A B C D E : 𝕄) (h1 : SQ A B C D) (h2 : SQ A B C E) :
    E = D := by
  have h3 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h4⟩ := «lemma:diagonalsbisect» A B C D h3
  have h7 : BE B M D := (show MI B M D by bk).1
  have h8 : BE A M C := (show MI A M C by bk).1
  have h9 : RR D A B := h1.2.2.2.1
  have h10 : RR E A B := h2.2.2.2.1
  have h11 : NC D A B := «lemma:rightangleNC» D A B h9
  have h12 : NC E A B := «lemma:rightangleNC» E A B h10
  have h14 : EE A B D A := h1.2.2.1
  have h15 : EE A B E A := h2.2.2.1
  have h17 : EE E A D A := «lemma:congruencetransitive» E A A B D A (by bk) h14
  have h19 : EA E A B D A B := «lemma:Euclid4» E A B D A B h10 h9
  have h20 : (EE E B D B) ∧ (EA A E B A D B) ∧ (EA A B E A B D) := «proposition:04» A E A D B B (by bk) (by bk) h19
  obtain ⟨N, h25⟩ := «lemma:layoff» B E B M (by bk) (by bk)
  have h31 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h32 : RA B M D := «lemma:ray4» B D M (Or.inr (Or.inr (h7))) (by bk)
  have h33 : RA B D M := «lemma:ray5» B M D h32
  have h36 : EA A B D A B M := «lemma:equalangleshelper» A B D A B D A M (by bk) h31 h33
  have h38 : EA A B M A B E := «lemma:equalanglestransitive» A B M A B D A B E (by bk) (by bk)
  have h41 : EA A B E A B N := «lemma:equalangleshelper» A B E A B E A N (by bk) h31 (by bk)
  have h42 : EA A B M A B N := «lemma:equalanglestransitive» A B M A B E A B N h38 h41
  have h45 : EE A M A N := («proposition:04» B A B A M N (by bk) (by bk) h42).1
  have h46 : RR B C D := h1.2.2.2.2.2.1
  have h47 : RR B C E := h2.2.2.2.2.2.1
  have h48 : EA B C E B C D := «lemma:Euclid4» B C E B C D h47 h46
  have h49 : EE A B C D := h1.1
  have h50 : EE A B C E := h2.1
  have h52 : EE C E C D := «lemma:congruencetransitive» C E A B C D (by bk) h49
  have h53 : NC B C E := «lemma:rightangleNC» B C E h47
  have h54 : NC B C D := «lemma:rightangleNC» B C D h46
  have h56 : (EE B E B D) ∧ (EA C B E C B D) ∧ (EA C E B C D B) := «proposition:04» C B C B E D (by bk) h52 h48
  have h60 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl (show C = C by bk))) (by bk)
  have h61 : NC B C D := «lemma:rightangleNC» B C D h46
  have h64 : EA C B D C B M := «lemma:equalangleshelper» C B D C B D C M (by bk) h60 h33
  have h68 : EA C B E C B N := «lemma:equalangleshelper» C B E C B E C N (by bk) h60 (by bk)
  have h69 : EA C B E C B D := «lemma:equalanglestransitive» C B E C B E C B D (by bk) (by bk)
  have h72 : EA C B M C B E := «lemma:equalanglestransitive» C B M C B D C B E (by bk) (by bk)
  have h73 : EA C B M C B N := «lemma:equalanglestransitive» C B M C B E C B N h72 h68
  have h74 : EA M B C N B C := «lemma:equalanglesflip» C B M C B N h73
  have h76 : EE M C N C := («proposition:04» B M B N C C (by bk) (by bk) h74).1
  have h78 : BE A N C := «lemma:betweennesspreserved» A M A N C C h45 (by bk) h76 h8
  have h80 : RA A M C := «lemma:ray4» A C M (Or.inr (Or.inr (h8))) (by bk)
  have h82 : RA A N C := «lemma:ray4» A C N (Or.inr (Or.inr (h78))) (by bk)
  have h83 : RA A C N := «lemma:ray5» A N C h82
  have h84 : RA A C M := «lemma:ray5» A M C h80
  have h85 : M = N := «lemma:layoffunique» A C M N h84 h83 h45
  have h86 : RA B N E := «lemma:ray5» B E N (by bk)
  have h87 : RA B M D := «lemma:ray5» B D M h33
  have h88 : RA B M E := by subst h85; exact h86
  have h90 : E = D := «lemma:layoffunique» B M E D h88 h87 (by bk)
  exact h90

end Euclid
