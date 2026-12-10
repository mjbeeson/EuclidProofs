import EuclidLean.Basic
import EuclidLean.L_3_6b
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop10

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:12» (A B C : 𝕄) (h1 : NE A B) (h2 : NC A B C) :
    ∃ X, PA C X A B X := by
  have h5 : NE B C := by
    intro h3
    have h4 : CO A B C := Or.inr (Or.inr (Or.inl h3))
    exact nc_co_false h2 h4
  have h6 : NE C B := «lemma:inequalitysymmetric» B C h5
  obtain ⟨E, h7⟩ := «lemma:extension» C B C B h6 h6
  have h8 : BE C B E := h7.1
  have h9 : NE C E := («lemma:betweennotequal» C B E h8).2.2
  have h10 : NE E C := «lemma:inequalitysymmetric» C E h9
  obtain ⟨F, h11⟩ := «lemma:extension» E C E C h10 h10
  have h12 : EE C F E C := h11.2
  have h13 : EE E C C E := «cn:equalityreverse» E C
  have h14 : EE C E C E := «cn:congruencereflexive» C E
  have h15 : EE C F C E := «lemma:congruencetransitive» C F E C C E h12 h13
  have h16 : BE E B C := «axiom:betweennesssymmetry» C B E h8
  have h17 : BE E C F := h11.1
  have h18 : BE E B F := «lemma:3.6b» E B C F h16 h17
  obtain ⟨K, h19⟩ := «postulate:Euclid3» C E h9
  have h20 : EE C E C E := «cn:congruencereflexive» C E
  have h21 : EE C B C B := «cn:congruencereflexive» C B
  have h22 : (BE C B E) ∧ (EE C E C E) ∧ (EE C B C B) := ⟨h8, h14, h21⟩
  have h23 : LT C B C E := ⟨B, h8, h21⟩
  have h24 : IC B K := ⟨C, C, E, h19, Or.inr (h23)⟩
  obtain ⟨P, Q, h25⟩ := «postulate:line-circle» K C C E B A h19 h24 h1
  have h26 : BE A B Q := h25.2.1
  have h27 : ON P K := h25.2.2.1
  have h28 : ON Q K := h25.2.2.2.1
  have h29 : BE P B Q := h25.2.2.2.2
  have h30 : CO A B Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))
  have h31 : EE C P C E := «axiom:circle-center-radius» K C C E P h19 h27
  have h32 : EE C Q C E := «axiom:circle-center-radius» K C C E Q h19 h28
  have h33 : EE C E C Q := «lemma:congruencesymmetric» C Q C E h32
  have h34 : EE C P C Q := «lemma:congruencetransitive» C P C E C Q h31 h33
  have h35 : EE P C Q C := («lemma:congruenceflip» C P C Q h34).1
  have h36 : NE P Q := («lemma:betweennotequal» P B Q h29).2.2
  obtain ⟨M, h37⟩ := «proposition:10» P Q h36
  have h38 : BE P M Q := h37.1
  have h39 : EE M P M Q := h37.2
  have h40 : EE P M Q M := («lemma:congruenceflip» M P M Q h39).1
  have h41 : CO P M Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h38))))
  have h42 : CO P B Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  have h43 : CO P Q B := («lemma:collinearorder» P B Q h42).2.2.2.1
  have h44 : CO P Q M := («lemma:collinearorder» P M Q h41).2.2.2.1
  have h45 : NE P Q := h36
  have h46 : CO Q B M := «lemma:collinear4» P Q B M h43 h44 h45
  have h47 : CO Q B A := («lemma:collinearorder» A B Q h30).2.2.2.2
  have h48 : NE B Q := («lemma:betweennotequal» P B Q h29).1
  have h49 : NE Q B := «lemma:inequalitysymmetric» B Q h48
  have h50 : CO B M A := «lemma:collinear4» Q B M A h46 h47 h49
  have h51 : CO A B M := («lemma:collinearorder» B M A h50).2.2.1
  have h55 : NE M C := by
    intro h52
    have h53 : CO A B M := h51
    have h54 : CO A B C := by subst h52; exact h51
    exact nc_co_false h2 h54
  have h56 : RR P M C := ⟨Q, h38, h40, h35, h55⟩
  have h57 : M = M := «cn:equalityreflexive» M
  have h58 : CO C M M := Or.inr (Or.inr (Or.inl h57))
  have h59 : CO A B P := h25.1
  have h60 : CO A B Q := h30
  have h61 : CO A B M := h51
  have h62 : PA C M A B M := ⟨P, h58, h61, h59, h56⟩
  exact ⟨M, h62⟩

end Euclid
