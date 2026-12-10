import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_angleaddition
import EuclidAuto.L_anglesumcommutative
import EuclidAuto.L_anglesumrespectscongruence
import EuclidAuto.L_circleNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_extension
import EuclidAuto.L_radiiequal
import EuclidAuto.L_ray4
import EuclidAuto.Prop04
import EuclidAuto.Prop05
import EuclidAuto.Prop32
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.31A» (J G P Q A B C : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : BE B G C) (h6 : NE A B) (h7 : NE A C) :
    RR B A C := by
  have h8 : EE G B G A := «lemma:radiiequal» J G P Q B A h1 h3 h2
  have h9 : EE G C G A := «lemma:radiiequal» J G P Q C A h1 h4 h2
  have h10 : EE G B G C := «lemma:radiiequal» J G P Q B C h1 h3 h4
  have h15 : NC B C A := «lemma:circleNC» G B C A h10 h8 (by bk) (by bk) (by bk) (by bk)
  have h17 : CO B C B := Or.inr (Or.inl (show B = B by bk))
  have h18 : CO B G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h20 : NC B G A := «lemma:NChelper» B C A B G h15 h17 (by bk) (by bk)
  have h22 : TR G B A := (show NC G B A by bk)
  have h23 : IS G B A := ⟨h22, h8⟩
  have h24 : EA G B A G A B := «proposition:05» G B A h23
  have h27 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) (by bk)
  have h30 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h31 : EA G A B C B A := «lemma:equalangleshelper» G A B G B A C A (by bk) h27 h30
  have h34 : EA B A G C B A := «lemma:equalanglestransitive» B A G G A B C B A (by bk) h31
  have h36 : CO C B C := Or.inr (Or.inl (show C = C by bk))
  have h41 : NC C G A := «lemma:NChelper» C B A C G (by bk) h36 (by bk) (by bk)
  have h43 : TR G C A := (show NC G C A by bk)
  have h44 : IS G C A := ⟨h43, h9⟩
  have h45 : EA G C A G A C := «proposition:05» G C A h44
  have h49 : RA C G B := «lemma:ray4» C B G (Or.inr (Or.inr ((show BE C G B by bk)))) (by bk)
  have h51 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl (show A = A by bk))) (by bk)
  have h52 : EA G A C B C A := «lemma:equalangleshelper» G A C G C A B A (by bk) h49 h51
  have h56 : AS B A G G A C B A C := ⟨G, (show EA B A G B A G by bk), (show EA G A C G A C by bk), h5⟩
  have h57 : AS C B A B C A B A C := «lemma:anglesumrespectscongruence» B A G G A C B A C C B A B C A h56 h34 h52
  have h60 : AS C B A A C B B A C := «lemma:anglesumrespectscongruence» C B A B C A B A C C B A A C B h57 (by bk) (by bk)
  have h61 : AS A C B C B A B A C := («lemma:anglesumcommutative» C B A A C B B A C h60).2
  obtain ⟨F, h62⟩ := «lemma:extension» B A B A (by bk) (by bk)
  have h65 : TR C B A := (show NC C B A by bk)
  have h66 : AS A C B C B A C A F := «proposition:32» C B A F h65 (by bk)
  have h69 : EA B A C C A F := «lemma:angleaddition» A C B C B A B A C A C B C B A C A F h61 (by bk) (by bk) h66
  have h70 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B A F by bk)))))
  have h71 : CO B A A := Or.inr (Or.inr (Or.inl (show A = A by bk)))
  have h74 : NC A F C := «lemma:NChelper» B A C A F (by bk) h71 h70 (by bk)
  have h77 : EA B A C F A C := «lemma:equalanglestransitive» B A C C A F F A C h69 (by bk)
  have h83 : EE B C F C := («proposition:04» A B A F C C (by bk) (by bk) h77).1
  have h84 : RR B A C := ⟨F, (show BE B A F by bk), (show EE B A F A by bk), h83, h7⟩
  exact h84

end Euclid
