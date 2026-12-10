import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleaddition
import EuclidLean.L_anglesumcommutative
import EuclidLean.L_anglesumrespectscongruence
import EuclidLean.L_betweennotequal
import EuclidLean.L_circleNC
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.Prop04
import EuclidLean.Prop05
import EuclidLean.Prop32

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.31A» (J G P Q A B C : 𝕄) (h1 : CI J G P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : BE B G C) (h6 : NE A B) (h7 : NE A C) :
    RR B A C := by
  have h8 : EE G B G A := «lemma:radiiequal» J G P Q B A h1 h3 h2
  have h9 : EE G C G A := «lemma:radiiequal» J G P Q C A h1 h4 h2
  have h10 : EE G B G C := «lemma:radiiequal» J G P Q B C h1 h3 h4
  have h11 : NE B G := («lemma:betweennotequal» B G C h5).2.1
  have h12 : NE B C := («lemma:betweennotequal» B G C h5).2.2
  have h13 : NE B A := «lemma:inequalitysymmetric» A B h6
  have h14 : NE C A := «lemma:inequalitysymmetric» A C h7
  have h15 : NC B C A := «lemma:circleNC» G B C A h10 h8 h11 h12 h13 h14
  have h16 : B = B := «cn:equalityreflexive» B
  have h17 : CO B C B := Or.inr (Or.inl h16)
  have h18 : CO B G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  have h19 : CO B C G := («lemma:collinearorder» B G C h18).2.2.2.1
  have h20 : NC B G A := «lemma:NChelper» B C A B G h15 h17 h19 h11
  have h21 : NC G B A := («lemma:NCorder» B G A h20).1
  have h22 : TR G B A := h21
  have h23 : IS G B A := ⟨h22, h8⟩
  have h24 : EA G B A G A B := «proposition:05» G B A h23
  have h25 : EA G A B G B A := «lemma:equalanglessymmetric» G B A G A B h24
  have h26 : (BE B C G) ∨ (C = G) ∨ (BE B G C) := Or.inr (Or.inr (h5))
  have h27 : RA B G C := «lemma:ray4» B C G (Or.inr (Or.inr (h5))) h11
  have h28 : A = A := «cn:equalityreflexive» A
  have h29 : (BE B A A) ∨ (A = A) ∨ (BE B A A) := Or.inr (Or.inl h28)
  have h30 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h28)) h13
  have h31 : EA G A B C B A := «lemma:equalangleshelper» G A B G B A C A h25 h27 h30
  have h32 : NC B A G := («lemma:NCorder» G B A h21).2.1
  have h33 : EA B A G G A B := «lemma:ABCequalsCBA» B A G h32
  have h34 : EA B A G C B A := «lemma:equalanglestransitive» B A G G A B C B A h33 h31
  have h35 : C = C := «cn:equalityreflexive» C
  have h36 : CO C B C := Or.inr (Or.inl h35)
  have h37 : CO C B G := («lemma:collinearorder» B C G h19).1
  have h38 : NE G C := («lemma:betweennotequal» B G C h5).1
  have h39 : NE C G := «lemma:inequalitysymmetric» G C h38
  have h40 : NC C B A := («lemma:NCorder» B C A h15).1
  have h41 : NC C G A := «lemma:NChelper» C B A C G h40 h36 h37 h39
  have h42 : NC G C A := («lemma:NCorder» C G A h41).1
  have h43 : TR G C A := h42
  have h44 : IS G C A := ⟨h43, h9⟩
  have h45 : EA G C A G A C := «proposition:05» G C A h44
  have h46 : EA G A C G C A := «lemma:equalanglessymmetric» G C A G A C h45
  have h47 : BE C G B := «axiom:betweennesssymmetry» B G C h5
  have h48 : (BE C B G) ∨ (B = G) ∨ (BE C G B) := Or.inr (Or.inr (h47))
  have h49 : RA C G B := «lemma:ray4» C B G (Or.inr (Or.inr (h47))) h39
  have h50 : (BE C A A) ∨ (A = A) ∨ (BE C A A) := Or.inr (Or.inl h28)
  have h51 : RA C A A := «lemma:ray4» C A A (Or.inr (Or.inl h28)) h14
  have h52 : EA G A C B C A := «lemma:equalangleshelper» G A C G C A B A h46 h49 h51
  have h53 : NC G A C := («lemma:NCorder» C G A h41).2.1
  have h54 : EA B A G B A G := «lemma:equalanglesreflexive» B A G h32
  have h55 : EA G A C G A C := «lemma:equalanglesreflexive» G A C h53
  have h56 : AS B A G G A C B A C := ⟨G, h54, h55, h5⟩
  have h57 : AS C B A B C A B A C := «lemma:anglesumrespectscongruence» B A G G A C B A C C B A B C A h56 h34 h52
  have h58 : EA B C A A C B := «lemma:ABCequalsCBA» B C A h15
  have h59 : EA C B A C B A := «lemma:equalanglesreflexive» C B A h40
  have h60 : AS C B A A C B B A C := «lemma:anglesumrespectscongruence» C B A B C A B A C C B A A C B h57 h59 h58
  have h61 : AS A C B C B A B A C := («lemma:anglesumcommutative» C B A A C B B A C h60).2
  obtain ⟨F, h62⟩ := «lemma:extension» B A B A h13 h13
  have h63 : BE B A F := h62.1
  have h64 : EE A F B A := h62.2
  have h65 : TR C B A := h40
  have h66 : AS A C B C B A C A F := «proposition:32» C B A F h65 h63
  have h67 : NC A C B := («lemma:NCorder» C B A h40).2.2.1
  have h68 : EA A C B A C B := «lemma:equalanglesreflexive» A C B h67
  have h69 : EA B A C C A F := «lemma:angleaddition» A C B C B A B A C A C B C B A C A F h61 h68 h59 h66
  have h70 : CO B A F := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h63))))
  have h71 : CO B A A := Or.inr (Or.inr (Or.inl h28))
  have h72 : NC B A C := («lemma:NCorder» C B A h40).2.1
  have h73 : NE A F := («lemma:betweennotequal» B A F h63).1
  have h74 : NC A F C := «lemma:NChelper» B A C A F h72 h71 h70 h73
  have h75 : NC C A F := («lemma:NCorder» A F C h74).2.2.1
  have h76 : EA C A F F A C := «lemma:ABCequalsCBA» C A F h75
  have h77 : EA B A C F A C := «lemma:equalanglestransitive» B A C C A F F A C h69 h76
  have h78 : EE B A A F := «lemma:congruencesymmetric» A F B A h64
  have h79 : EE A B A F := («lemma:congruenceflip» B A A F h78).2.1
  have h80 : EE F A B A := («lemma:congruenceflip» A F B A h64).2.1
  have h81 : EE B A F A := «lemma:congruencesymmetric» F A B A h80
  have h82 : EE A C A C := «cn:congruencereflexive» A C
  have h83 : EE B C F C := («proposition:04» A B A F C C h79 h82 h77).1
  have h84 : RR B A C := ⟨F, h63, h81, h83, h7⟩
  exact h84

end Euclid
