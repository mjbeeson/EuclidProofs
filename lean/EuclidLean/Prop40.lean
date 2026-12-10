import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearparallel
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.Prop31short
import EuclidLean.Prop38
import EuclidLean.Prop39

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:40» (B C H E A D : 𝕄) (h1 : EE B C H E) (h2 : ET A B C D H E) (h3 : TR A B C) (h4 : TR D H E) (h5 : CO B C H) (h6 : CO B C E) (h7 : SS A D B C) (h8 : NE A D) :
    PR A D B C := by
  have h9 : NC D H E := h4
  have h10 : NE H E := («lemma:NCdistinct» D H E h9).2.1
  have h11 : NE E H := «lemma:inequalitysymmetric» H E h10
  obtain ⟨R, h12⟩ := «lemma:extension» E H E H h11 h11
  have h13 : BE E H R := h12.1
  have h14 : BE R H E := «axiom:betweennesssymmetry» E H R h13
  have h15 : NC H E D := («lemma:NCorder» D H E h9).2.1
  have h16 : CO R H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
  have h17 : CO H E R := («lemma:collinearorder» R H E h16).2.1
  have h18 : E = E := «cn:equalityreflexive» E
  have h19 : CO H E E := Or.inr (Or.inr (Or.inl h18))
  have h20 : NE R E := («lemma:betweennotequal» R H E h14).2.2
  have h21 : NC R E D := «lemma:NChelper» H E D R E h15 h17 h19 h20
  obtain ⟨P, Q, M, h22⟩ := «proposition:31short» R H E D h14 h21
  have h23 : BE P D Q := h22.1
  have h24 : PR P Q R E := h22.2.2.1
  have h25 : CO R E H := («lemma:collinearorder» R H E h16).2.2.2.1
  have h26 : PR P Q H E := «lemma:collinearparallel» P Q R E H h24 h25 h10
  have h27 : CO P D Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23))))
  have h28 : CO P Q D := («lemma:collinearorder» P D Q h27).2.2.2.1
  have h29 : EE H E B C := «lemma:congruencesymmetric» B C H E h1
  have h30 : CO C B H := («lemma:collinearorder» B C H h5).1
  have h31 : CO C B E := («lemma:collinearorder» B C E h6).1
  have h32 : NC A B C := h3
  have h33 : NE B C := («lemma:NCdistinct» A B C h32).2.1
  have h34 : NE C B := «lemma:inequalitysymmetric» B C h33
  have h35 : CO B H E := «lemma:collinear4» C B H E h30 h31 h34
  have h36 : CO H E B := («lemma:collinearorder» B H E h35).2.1
  have h37 : CO B C H := («lemma:collinearorder» C B H h30).1
  have h38 : CO B C E := («lemma:collinearorder» C B E h31).1
  have h39 : CO C H E := «lemma:collinear4» B C H E h37 h38 h33
  have h40 : CO H E C := («lemma:collinearorder» C H E h39).2.1
  have h41 : ET D H E D B C := «proposition:38» P Q H E D D B C h26 h28 h28 h29 h36 h40
  have h42 : ET A B C D B C := «axiom:ETtransitive» A B C D H E D B C h2 h41
  have h43 : NC H E D := («lemma:NCorder» D H E h9).2.1
  have h44 : CO H E B := h36
  have h45 : CO H E C := h40
  have h46 : NE B C := h33
  have h47 : NC B C D := «lemma:NChelper» H E D B C h43 h44 h45 h46
  have h48 : NC D B C := («lemma:NCorder» B C D h47).2.2.1
  have h49 : TR D B C := h48
  have h50 : PR A D B C := «proposition:39» A B C D h3 h49 h7 h42 h8
  exact h50

end Euclid
