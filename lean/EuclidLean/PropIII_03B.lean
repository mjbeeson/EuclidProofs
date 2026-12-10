import EuclidLean.Basic
import EuclidLean.L_ABCequalsCBA
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop05
import EuclidLean.Prop26B

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.03B» (J E A C D B F : 𝕄) (h1 : CI J E E A) (h2 : ON C J) (h3 : ON D J) (h4 : ON A J) (h5 : ON B J) (h6 : RR A F E) (h7 : RR B F E) (h8 : BE A F B) (h9 : NC A B E) :
    MI A F B := by
  have h10 : EE E A E B := «lemma:radiiequal» J E E A A B h1 h4 h5
  have h11 : NC E A B := («lemma:NCorder» A B E h9).2.2.1
  have h12 : TR E A B := h11
  have h13 : IS E A B := ⟨h12, h10⟩
  have h14 : EA E A B E B A := «proposition:05» E A B h13
  have h15 : NE A B := («lemma:betweennotequal» A F B h8).2.2
  have h16 : NE B A := «lemma:inequalitysymmetric» A B h15
  have h17 : RA A B F := «lemma:ray4» A F B (Or.inl h8) h15
  have h18 : BE B F A := «axiom:betweennesssymmetry» A F B h8
  have h19 : RA B A F := «lemma:ray4» B F A (Or.inl h18) h16
  have h20 : NE A E := («lemma:NCdistinct» A B E h9).2.2.1
  have h21 : NE B E := («lemma:NCdistinct» A B E h9).2.1
  have h22 : E = E := «cn:equalityreflexive» E
  have h23 : RA A E E := «lemma:ray4» A E E (Or.inr (Or.inl h22)) h20
  have h24 : RA B E E := «lemma:ray4» B E E (Or.inr (Or.inl h22)) h21
  have h25 : NC E B A := («lemma:NCorder» E A B h11).2.2.2.1
  have h26 : EA E A B E A B := «lemma:equalanglesreflexive» E A B h11
  have h27 : EA E B A E B A := «lemma:equalanglesreflexive» E B A h25
  have h28 : EA E A B E A F := «lemma:equalangleshelper» E A B E A B E F h26 h23 h17
  have h29 : EA E B A E B F := «lemma:equalangleshelper» E B A E B A E F h27 h24 h19
  have h30 : EA E A F E A B := «lemma:equalanglessymmetric» E A B E A F h28
  have h31 : EA E A F E B A := «lemma:equalanglestransitive» E A F E A B E B A h30 h14
  have h32 : EA E A F E B F := «lemma:equalanglestransitive» E A F E B A E B F h31 h29
  have h33 : EA A F E B F E := «lemma:Euclid4» A F E B F E h6 h7
  have h34 : NC A F E := «lemma:rightangleNC» A F E h6
  have h35 : NC E F A := («lemma:NCorder» A F E h34).2.2.2.2
  have h36 : NC B F E := «lemma:rightangleNC» B F E h7
  have h37 : NC E F B := («lemma:NCorder» B F E h36).2.2.2.2
  have h38 : EA E F A A F E := «lemma:ABCequalsCBA» E F A h35
  have h39 : EA E F A B F E := «lemma:equalanglestransitive» E F A A F E B F E h38 h33
  have h40 : EA B F E E F B := «lemma:ABCequalsCBA» B F E h36
  have h41 : EA E F A E F B := «lemma:equalanglestransitive» E F A B F E E F B h39 h40
  have h42 : EE E F E F := «cn:congruencereflexive» E F
  have h43 : NC B A E := («lemma:NCorder» A B E h9).1
  have h44 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
  have h45 : CO B A F := («lemma:collinearorder» A F B h44).2.2.1
  have h46 : A = A := «cn:equalityreflexive» A
  have h47 : CO B A A := Or.inr (Or.inr (Or.inl h46))
  have h48 : NE A F := («lemma:betweennotequal» A F B h8).2.1
  have h49 : NE F A := «lemma:inequalitysymmetric» A F h48
  have h50 : NC F A E := «lemma:NChelper» B A E F A h43 h45 h47 h49
  have h51 : NC E A F := («lemma:NCorder» A F E h34).2.2.1
  have h52 : CO A B F := («lemma:collinearorder» B A F h45).1
  have h53 : B = B := «cn:equalityreflexive» B
  have h54 : CO A B B := Or.inr (Or.inr (Or.inl h53))
  have h55 : NE F B := («lemma:betweennotequal» A F B h8).1
  have h56 : NC F B E := «lemma:NChelper» A B E F B h9 h52 h54 h55
  have h57 : NC E B F := («lemma:NCorder» B F E h36).2.2.1
  have h58 : TR E A F := h51
  have h59 : TR E B F := h57
  have h60 : EE A F B F := («proposition:26B» E A F E B F h58 h59 h32 h33 h10).1
  have h61 : EE A F F B := («lemma:congruenceflip» A F B F h60).2.2
  have h62 : MI A F B := ⟨h8, h61⟩
  exact h62

end Euclid
