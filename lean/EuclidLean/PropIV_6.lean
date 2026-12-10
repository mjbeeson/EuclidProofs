import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_III_31A
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_centernotoncircle
import EuclidLean.L_collinearright
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_radiiequal
import EuclidLean.L_rightangleNC
import EuclidLean.Prop04
import EuclidLean.Prop11

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:IV.6» (J E P Q A : 𝕄) (h1 : CI J E P Q) (h2 : ON A J) :
    ∃ B C D, (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (SQ A B C D) := by
  have h3 : NE E A := «lemma:centernotoncircle» J E P Q A h1 h2
  have h4 : NE A E := «lemma:inequalitysymmetric» E A h3
  have h5 : EE E A P Q := «axiom:circle-center-radius» J E P Q A h1 h2
  have h6 : NE P Q := «axiom:nocollapse» E A P Q h3 h5
  have h7 : E = E := «cn:equalityreflexive» E
  have h8 : (E = E) ∨ (LT E E P Q) := Or.inl h7
  have h9 : IC E J := ⟨E, P, Q, h1, Or.inl h7⟩
  obtain ⟨a, C, h10⟩ := «postulate:line-circle» J E P Q E A h1 h9 h4
  have h11 : BE A E C := h10.2.1
  have h12 : ON C J := h10.2.2.2.1
  obtain ⟨t, h13⟩ := «proposition:11» A E C h11
  have h14 : NC A E t := «lemma:rightangleNC» A E t h13
  have h15 : NE E t := («lemma:NCdistinct» A E t h14).2.1
  have h16 : NE t E := «lemma:inequalitysymmetric» E t h15
  obtain ⟨B, D, h17⟩ := «postulate:line-circle» J E P Q E t h1 h9 h16
  have h18 : CO t E B := h17.1
  have h19 : BE t E D := h17.2.1
  have h20 : ON B J := h17.2.2.1
  have h21 : ON D J := h17.2.2.2.1
  have h22 : BE B E D := h17.2.2.2.2
  have h23 : EE E B P Q := «axiom:circle-center-radius» J E P Q B h1 h20
  have h24 : NE E B := «lemma:centernotoncircle» J E P Q B h1 h20
  have h25 : NE B E := «lemma:inequalitysymmetric» E B h24
  have h26 : RR t E A := «lemma:8.2» A E t h13
  have h27 : RR B E A := «lemma:collinearright» t E A B h26 h18 h25
  have h28 : RR A E B := «lemma:8.2» B E A h27
  have h29 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11))))
  have h30 : NE E C := («lemma:betweennotequal» A E C h11).1
  have h31 : NE C E := «lemma:inequalitysymmetric» E C h30
  have h32 : RR C E B := «lemma:collinearright» A E B C h28 h29 h31
  have h33 : RR B E C := «lemma:8.2» C E B h32
  have h34 : CO B E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h22))))
  have h35 : NE E D := («lemma:betweennotequal» B E D h22).1
  have h36 : NE D E := «lemma:inequalitysymmetric» E D h35
  have h37 : RR D E C := «lemma:collinearright» B E C D h33 h34 h36
  have h38 : RR C E D := «lemma:8.2» D E C h37
  have h39 : RR D E A := «lemma:collinearright» B E A D h27 h34 h36
  have h40 : EE E A E B := «lemma:radiiequal» J E P Q A B h1 h2 h20
  have h41 : EE E B E C := «lemma:radiiequal» J E P Q B C h1 h20 h12
  have h42 : EE E C E D := «lemma:radiiequal» J E P Q C D h1 h12 h21
  have h43 : EE E D E A := «lemma:radiiequal» J E P Q D A h1 h21 h2
  have h44 : EE E A E C := «lemma:radiiequal» J E P Q A C h1 h2 h12
  have h45 : EE E B E D := «lemma:radiiequal» J E P Q B D h1 h20 h21
  have h46 : EA A E B B E C := «lemma:Euclid4» A E B B E C h28 h33
  have h47 : EE A B B C := («proposition:04» E A E B B C h40 h41 h46).1
  have h48 : EA A E B C E D := «lemma:Euclid4» A E B C E D h28 h38
  have h49 : EE A B C D := («proposition:04» E A E C B D h44 h45 h48).1
  have h50 : EA A E B D E A := «lemma:Euclid4» A E B D E A h28 h39
  have h51 : EE E A E D := «lemma:radiiequal» J E P Q A D h1 h2 h21
  have h52 : EE E B E A := «lemma:radiiequal» J E P Q B A h1 h20 h2
  have h53 : EE A B D A := («proposition:04» E A E D B A h51 h52 h50).1
  have h54 : NC A E B := «lemma:rightangleNC» A E B h28
  have h55 : NE A B := («lemma:NCdistinct» A E B h54).2.2.1
  have h56 : NE B A := «lemma:inequalitysymmetric» A B h55
  have h57 : NC D E A := «lemma:rightangleNC» D E A h39
  have h58 : NE D A := («lemma:NCdistinct» D E A h57).2.2.1
  have h59 : NE A D := «lemma:inequalitysymmetric» D A h58
  have h60 : RR B A D := «lemma:III.31A» J E P Q A B D h1 h2 h20 h21 h22 h55 h59
  have h61 : RR D A B := «lemma:8.2» B A D h60
  have h62 : NC B E C := «lemma:rightangleNC» B E C h33
  have h63 : NE B C := («lemma:NCdistinct» B E C h62).2.2.1
  have h64 : RR A B C := «lemma:III.31A» J E P Q B A C h1 h20 h2 h12 h11 h56 h63
  have h65 : NC C E D := «lemma:rightangleNC» C E D h38
  have h66 : NE C D := («lemma:NCdistinct» C E D h65).2.2.1
  have h67 : NE C B := «lemma:inequalitysymmetric» B C h63
  have h68 : RR B C D := «lemma:III.31A» J E P Q C B D h1 h12 h20 h21 h22 h67 h66
  have h69 : NE D C := «lemma:inequalitysymmetric» C D h66
  have h70 : BE C E A := «axiom:betweennesssymmetry» A E C h11
  have h71 : RR C D A := «lemma:III.31A» J E P Q D C A h1 h21 h12 h2 h70 h69 h58
  have h72 : SQ A B C D := ⟨h49, h47, h53, h61, h64, h68, h71⟩
  have h73 : (ON B J) ∧ (ON C J) ∧ (ON D J) ∧ (SQ A B C D) := ⟨h20, h12, h21, h72⟩
  exact ⟨B, C, D, h73⟩

end Euclid
