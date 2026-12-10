import EuclidLean.Basic
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:cutsymmetric» (A B C D E : 𝕄) (h1 : CU A B C D E) :
    CU C D A B E := by
  have h2 : (BE A E B) ∧ (BE C E D) ∧ (NC A B C) ∧ (NC A B D) := h1
  have h3 : BE A E B := h2.1
  have h4 : BE C E D := h2.2.1
  have h5 : NC A B C := h2.2.2.1
  have h6 : NC A B D := h2.2.2.2
  have h8 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h9 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  have h10 : CO A B E := («lemma:collinearorder» A E B h8).2.2.2.1
  have h11 : NE A E := («lemma:betweennotequal» A E B h3).2.1
  have h12 : NE E A := «lemma:inequalitysymmetric» A E h11
  have h13 : A = A := «cn:equalityreflexive» A
  have h14 : CO A B A := Or.inr (Or.inl h13)
  have h15 : NC A E C := «lemma:NChelper» A B C A E h5 h14 h10 h11
  have h16 : NC C E A := («lemma:NCorder» A E C h15).2.2.2.2
  have h17 : CO D E C := («lemma:collinearorder» C E D h9).2.2.2.2
  have h18 : NC A E D := «lemma:NChelper» A B D A E h6 h14 h10 h11
  have h19 : NC D E A := («lemma:NCorder» A E D h18).2.2.2.2
  have h20 : NE C D := («lemma:betweennotequal» C E D h4).2.2
  have h21 : NE D C := «lemma:inequalitysymmetric» C D h20
  have h22 : D = D := «cn:equalityreflexive» D
  have h23 : CO D E D := Or.inr (Or.inl h22)
  have h24 : NC D C A := «lemma:NChelper» D E A D C h19 h23 h17 h21
  have h25 : NC C D A := («lemma:NCorder» D C A h24).1
  have h26 : NC B A C := («lemma:NCorder» A B C h5).1
  have h27 : B = B := «cn:equalityreflexive» B
  have h28 : CO B A B := Or.inr (Or.inl h27)
  have h29 : CO A E B := («lemma:collinearorder» A B E h10).2.2.2.1
  have h30 : E = E := «cn:equalityreflexive» E
  have h31 : CO A E E := Or.inr (Or.inr (Or.inl h30))
  have h32 : NE C E := («lemma:betweennotequal» C E D h4).2.1
  have h33 : CO C E E := Or.inr (Or.inr (Or.inl h30))
  have h34 : CO C E D := h9
  have h35 : NE E B := («lemma:betweennotequal» A E B h3).1
  have h36 : NE B E := «lemma:inequalitysymmetric» E B h35
  have h37 : NC B E D := «lemma:NChelper» A E D B E h18 h29 h31 h36
  have h38 : NC D E B := («lemma:NCorder» B E D h37).2.2.2.2
  have h39 : NC D C B := «lemma:NChelper» D E B D C h38 h23 h17 h21
  have h40 : NC C D B := («lemma:NCorder» D C B h39).1
  have h41 : (BE C E D) ∧ (BE A E B) ∧ (NC C D A) ∧ (NC C D B) := ⟨h4, h3, h25, h40⟩
  have h42 : CU C D A B E := ⟨h4, h3, h25, h40⟩
  exact h42

end Euclid
