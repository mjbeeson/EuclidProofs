import EuclidLean.Basic
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennesspreserved
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_diagonalsbisect
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_layoff
import EuclidLean.L_layoffunique
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rightangleNC
import EuclidLean.L_squareparallelogram
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:squareunique» (A B C D E : 𝕄) (h1 : SQ A B C D) (h2 : SQ A B C E) :
    E = D := by
  have h3 : PG A B C D := «lemma:squareparallelogram» A B C D h1
  obtain ⟨M, h4⟩ := «lemma:diagonalsbisect» A B C D h3
  have h5 : MI A M C := h4.1
  have h6 : MI B M D := h4.2
  have h7 : BE B M D := h6.1
  have h8 : BE A M C := h5.1
  have h9 : RR D A B := h1.2.2.2.1
  have h10 : RR E A B := h2.2.2.2.1
  have h11 : NC D A B := «lemma:rightangleNC» D A B h9
  have h12 : NC E A B := «lemma:rightangleNC» E A B h10
  have h13 : EE A B A B := «cn:congruencereflexive» A B
  have h14 : EE A B D A := h1.2.2.1
  have h15 : EE A B E A := h2.2.2.1
  have h16 : EE E A A B := «lemma:congruencesymmetric» A B E A h15
  have h17 : EE E A D A := «lemma:congruencetransitive» E A A B D A h16 h14
  have h18 : EE A E A D := («lemma:congruenceflip» E A D A h17).1
  have h19 : EA E A B D A B := «lemma:Euclid4» E A B D A B h10 h9
  have h20 : (EE E B D B) ∧ (EA A E B A D B) ∧ (EA A B E A B D) := «proposition:04» A E A D B B h18 h13 h19
  have h21 : EA A B E A B D := h20.2.2
  have h22 : EA A B D A B E := «lemma:equalanglessymmetric» A B E A B D h21
  have h23 : NE B E := («lemma:NCdistinct» E A B h12).2.2.2.2.2
  have h24 : NE B M := («lemma:betweennotequal» B M D h7).2.1
  obtain ⟨N, h25⟩ := «lemma:layoff» B E B M h23 h24
  have h26 : RA B E N := h25.1
  have h27 : EE B N B M := h25.2
  have h28 : EE B M B N := «lemma:congruencesymmetric» B N B M h27
  have h29 : A = A := «cn:equalityreflexive» A
  have h30 : NE B A := («lemma:NCdistinct» E A B h12).2.2.2.2.1
  have h31 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h29)) h30
  have h32 : RA B M D := «lemma:ray4» B D M (Or.inr (Or.inr (h7))) h24
  have h33 : RA B D M := «lemma:ray5» B M D h32
  have h34 : NC A B D := («lemma:NCorder» D A B h11).2.1
  have h35 : EA A B D A B D := «lemma:equalanglesreflexive» A B D h34
  have h36 : EA A B D A B M := «lemma:equalangleshelper» A B D A B D A M h35 h31 h33
  have h37 : EA A B M A B D := «lemma:equalanglessymmetric» A B D A B M h36
  have h38 : EA A B M A B E := «lemma:equalanglestransitive» A B M A B D A B E h37 h22
  have h39 : NC A B E := («lemma:NCorder» E A B h12).2.1
  have h40 : EA A B E A B E := «lemma:equalanglesreflexive» A B E h39
  have h41 : EA A B E A B N := «lemma:equalangleshelper» A B E A B E A N h40 h31 h26
  have h42 : EA A B M A B N := «lemma:equalanglestransitive» A B M A B E A B N h38 h41
  have h43 : EE B M B N := h28
  have h44 : EE B A B A := «cn:congruencereflexive» B A
  have h45 : EE A M A N := («proposition:04» B A B A M N h44 h43 h42).1
  have h46 : RR B C D := h1.2.2.2.2.2.1
  have h47 : RR B C E := h2.2.2.2.2.2.1
  have h48 : EA B C E B C D := «lemma:Euclid4» B C E B C D h47 h46
  have h49 : EE A B C D := h1.1
  have h50 : EE A B C E := h2.1
  have h51 : EE C E A B := «lemma:congruencesymmetric» A B C E h50
  have h52 : EE C E C D := «lemma:congruencetransitive» C E A B C D h51 h49
  have h53 : NC B C E := «lemma:rightangleNC» B C E h47
  have h54 : NC B C D := «lemma:rightangleNC» B C D h46
  have h55 : EE C B C B := «cn:congruencereflexive» C B
  have h56 : (EE B E B D) ∧ (EA C B E C B D) ∧ (EA C E B C D B) := «proposition:04» C B C B E D h55 h52 h48
  have h57 : EA C B E C B D := h56.2.1
  have h58 : NE B C := («lemma:NCdistinct» B C D h54).1
  have h59 : C = C := «cn:equalityreflexive» C
  have h60 : RA B C C := «lemma:ray4» B C C (Or.inr (Or.inl h59)) h58
  have h61 : NC B C D := «lemma:rightangleNC» B C D h46
  have h62 : NC C B D := («lemma:NCorder» B C D h61).1
  have h63 : EA C B D C B D := «lemma:equalanglesreflexive» C B D h62
  have h64 : EA C B D C B M := «lemma:equalangleshelper» C B D C B D C M h63 h60 h33
  have h65 : NC C B E := («lemma:NCorder» B C E h53).1
  have h66 : EA C B E C B E := «lemma:equalanglesreflexive» C B E h65
  have h67 : RA B E N := h25.1
  have h68 : EA C B E C B N := «lemma:equalangleshelper» C B E C B E C N h66 h60 h67
  have h69 : EA C B E C B D := «lemma:equalanglestransitive» C B E C B E C B D h66 h57
  have h70 : EA C B D C B E := «lemma:equalanglessymmetric» C B E C B D h69
  have h71 : EA C B M C B D := «lemma:equalanglessymmetric» C B D C B M h64
  have h72 : EA C B M C B E := «lemma:equalanglestransitive» C B M C B D C B E h71 h70
  have h73 : EA C B M C B N := «lemma:equalanglestransitive» C B M C B E C B N h72 h68
  have h74 : EA M B C N B C := «lemma:equalanglesflip» C B M C B N h73
  have h75 : EE B C B C := «cn:congruencereflexive» B C
  have h76 : EE M C N C := («proposition:04» B M B N C C h43 h75 h74).1
  have h77 : EE A C A C := «cn:congruencereflexive» A C
  have h78 : BE A N C := «lemma:betweennesspreserved» A M A N C C h45 h77 h76 h8
  have h79 : NE A M := («lemma:betweennotequal» A M C h8).2.1
  have h80 : RA A M C := «lemma:ray4» A C M (Or.inr (Or.inr (h8))) h79
  have h81 : NE A N := («lemma:betweennotequal» A N C h78).2.1
  have h82 : RA A N C := «lemma:ray4» A C N (Or.inr (Or.inr (h78))) h81
  have h83 : RA A C N := «lemma:ray5» A N C h82
  have h84 : RA A C M := «lemma:ray5» A M C h80
  have h85 : M = N := «lemma:layoffunique» A C M N h84 h83 h45
  have h86 : RA B N E := «lemma:ray5» B E N h67
  have h87 : RA B M D := «lemma:ray5» B D M h33
  have h88 : RA B M E := by subst h85; exact h86
  have h89 : EE B E B D := h56.1
  have h90 : E = D := «lemma:layoffunique» B M E D h88 h87 h89
  exact h90

end Euclid
