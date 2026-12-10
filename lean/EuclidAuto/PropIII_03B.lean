import EuclidAuto.Basic
import EuclidAuto.L_Euclid4
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop05
import EuclidAuto.Prop26B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.03B» (J E A C D B F : 𝕄) (h1 : CI J E E A) (h2 : ON C J) (h3 : ON D J) (h4 : ON A J) (h5 : ON B J) (h6 : RR A F E) (h7 : RR B F E) (h8 : BE A F B) (h9 : NC A B E) :
    MI A F B := by
  have h10 : EE E A E B := «lemma:radiiequal» J E E A A B h1 h4 h5
  have h12 : TR E A B := (show NC E A B by bk)
  have h13 : IS E A B := ⟨h12, h10⟩
  have h14 : EA E A B E B A := «proposition:05» E A B h13
  have h17 : RA A B F := «lemma:ray4» A F B (Or.inl h8) (by bk)
  have h19 : RA B A F := «lemma:ray4» B F A (Or.inl (show BE B F A by bk)) (by bk)
  have h23 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h24 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl (show E = E by bk))) (by bk)
  have h28 : EA E A B E A F := «lemma:equalangleshelper» E A B E A B E F (by bk) h23 h17
  have h29 : EA E B A E B F := «lemma:equalangleshelper» E B A E B A E F (by bk) h24 h19
  have h31 : EA E A F E B A := «lemma:equalanglestransitive» E A F E A B E B A (by bk) h14
  have h32 : EA E A F E B F := «lemma:equalanglestransitive» E A F E B A E B F h31 h29
  have h33 : EA A F E B F E := «lemma:Euclid4» A F E B F E h6 h7
  have h34 : NC A F E := «lemma:rightangleNC» A F E h6
  have h36 : NC B F E := «lemma:rightangleNC» B F E h7
  have h39 : EA E F A B F E := «lemma:equalanglestransitive» E F A A F E B F E (by bk) h33
  have h41 : EA E F A E F B := «lemma:equalanglestransitive» E F A B F E E F B h39 (by bk)
  have h44 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h47 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h50 : NC F A E := «lemma:NChelper» B A E F A (by bk) (by bk) h47 (by bk)
  have h54 : CO A B B := Or.inr (Or.inr (Or.inl (show B = B by bk)))
  have h56 : NC F B E := «lemma:NChelper» A B E F B h9 (by bk) h54 (by bk)
  have h58 : TR E A F := (show NC E A F by bk)
  have h59 : TR E B F := (show NC E B F by bk)
  have h60 : EE A F B F := («proposition:26B» E A F E B F h58 h59 h32 h33 h10).1
  have h62 : MI A F B := ⟨h8, (show EE A F F B by bk)⟩
  exact h62

end Euclid
