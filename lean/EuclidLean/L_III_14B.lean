import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_altitudebisectsbase
import EuclidLean.L_betweennotequal
import EuclidLean.L_circleNC
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.L_rightangleNC
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.14B» (J E P Q A B C D F G : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A F B) (h7 : BE C G D) (h8 : RR A F E) (h9 : RR C G E) (h10 : EE E F E G) :
    EE A B C D := by
  have h11 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h3
  have h12 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 h4 h5
  have h13 : EE A E B E := («lemma:congruenceflip» E A E B h11).1
  have h14 : EE C E D E := («lemma:congruenceflip» E C E D h12).1
  have h15 : MI A F B := «lemma:altitudebisectsbase» A F B E h6 h13 h8
  have h16 : MI C G D := «lemma:altitudebisectsbase» C G D E h7 h14 h9
  have h17 : EE A F F B := h15.2
  have h18 : EE C G G D := h16.2
  have h19 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 h4
  have h20 : EE A E C E := («lemma:congruenceflip» E A E C h19).1
  have h21 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 h3 h5
  have h22 : NE A F := («lemma:betweennotequal» A F B h6).2.1
  have h23 : NE F A := «lemma:inequalitysymmetric» A F h22
  have h24 : BE D G C := «axiom:betweennesssymmetry» C G D h7
  have h25 : NE D G := («lemma:betweennotequal» D G C h24).2.1
  obtain ⟨H, h26⟩ := «lemma:extension» D G F A h25 h23
  have h27 : BE D G H := h26.1
  have h28 : EE G H F A := h26.2
  have h29 : NE D H := («lemma:betweennotequal» D G H h27).2.2
  have h30 : NE H D := «lemma:inequalitysymmetric» D H h29
  have h31 : NE G H := («lemma:betweennotequal» D G H h27).1
  have h32 : NE H G := «lemma:inequalitysymmetric» G H h31
  have h33 : CO D G H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h27))))
  have h34 : CO D G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))
  have h35 : CO G H C := «lemma:collinear4» D G H C h33 h34 h25
  have h36 : CO C G H := («lemma:collinearorder» G H C h35).2.2.1
  have h37 : RR H G E := «lemma:collinearright» C G E H h9 h36 h32
  have h38 : EA A F E H G E := «lemma:Euclid4» A F E H G E h8 h37
  have h39 : EE F A G H := «lemma:congruencesymmetric» G H F A h28
  have h40 : EE F E G E := («lemma:congruenceflip» E F E G h10).1
  have h41 : EE A E H E := («proposition:04» F A G H E E h39 h40 h38).1
  have h42 : EE H E A E := «lemma:congruencesymmetric» A E H E h41
  have h43 : EE H E C E := «lemma:congruencetransitive» H E A E C E h42 h20
  have h44 : EE E H E C := («lemma:congruenceflip» H E C E h43).1
  have h45 : EE E H E D := «lemma:congruencetransitive» E H E C E D h44 h12
  have h46 : NE C D := («lemma:betweennotequal» C G D h7).2.2
  have h47 : NC H G E := «lemma:rightangleNC» H G E h37
  have h48 : NE H E := («lemma:NCdistinct» H G E h47).2.2.1
  have h56 : H = C := by
    have hf : (NE H C) → False := by
      intro h49
      have h50 : NC H C D := «lemma:circleNC» E H C D h44 h45 h48 h49 h30 h46
      have h51 : CO G D H := («lemma:collinearorder» D G H h33).1
      have h52 : CO G D C := («lemma:collinearorder» D G C h34).1
      have h53 : NE G D := «lemma:inequalitysymmetric» D G h25
      have h54 : CO D H C := «lemma:collinear4» G D H C h51 h52 h53
      have h55 : CO H C D := («lemma:collinearorder» D H C h54).2.1
      exact nc_co_false h50 h55
    exact Classical.byContradiction hf
  have h57 : EE G C F A := by subst h56; exact h28
  have h58 : EE F A G C := «lemma:congruencesymmetric» G C F A h57
  have h59 : EE A F C G := («lemma:congruenceflip» F A G C h58).1
  have h60 : EE F B A F := «lemma:congruencesymmetric» A F F B h17
  have h61 : EE F B C G := «lemma:congruencetransitive» F B A F C G h60 h59
  have h62 : EE F B G D := «lemma:congruencetransitive» F B C G G D h61 h18
  have h63 : EE A B C D := «cn:sumofparts» A F C G B D h59 h62 h6 h7
  exact h63

end Euclid
