import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_altitudebisectsbase
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_rightangleNC
import EuclidLean.Prop04

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:hypotenuseleg» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : RR a b c) (h3 : EE A C a c) (h4 : EE A B a b) :
    EE B C b c := by
  have h5 : NC A B C := «lemma:rightangleNC» A B C h1
  have h6 : NC a b c := «lemma:rightangleNC» a b c h2
  have h7 : NE C B := («lemma:NCdistinct» A B C h5).2.2.2.2.1
  have h8 : NE b c := («lemma:NCdistinct» a b c h6).2.1
  obtain ⟨H, h9⟩ := «lemma:extension» C B b c h7 h8
  have h10 : BE C B H := h9.1
  have h11 : EE B H b c := h9.2
  have h12 : RR C B A := «lemma:8.2» A B C h1
  have h13 : CO C B H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))
  have h14 : NE B H := («lemma:betweennotequal» C B H h10).1
  have h15 : NE H B := «lemma:inequalitysymmetric» B H h14
  have h16 : RR H B A := «lemma:collinearright» C B A H h12 h13 h15
  have h17 : RR A B H := «lemma:8.2» H B A h16
  have h18 : EA A B H a b c := «lemma:Euclid4» A B H a b c h17 h2
  have h19 : EE B A b a := («lemma:congruenceflip» A B a b h4).1
  have h20 : EE A H a c := («proposition:04» B A b a H c h19 h11 h18).1
  have h21 : EE a c A H := «lemma:congruencesymmetric» A H a c h20
  have h22 : EE A C A H := «lemma:congruencetransitive» A C a c A H h3 h21
  have h23 : EE C A H A := («lemma:congruenceflip» A C A H h22).1
  have h24 : MI C B H := «lemma:altitudebisectsbase» C B H A h10 h23 h12
  have h25 : EE C B B H := h24.2
  have h26 : EE B C B H := («lemma:congruenceflip» C B B H h25).2.1
  have h27 : EE B C b c := «lemma:congruencetransitive» B C B H b c h26 h11
  exact h27

end Euclid
