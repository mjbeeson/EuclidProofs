import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:13» (D B C A : 𝕄) (h1 : BE D B C) (h2 : NC A B C) :
    RT C B A A B D := by
  have h3 : A = A := «cn:equalityreflexive» A
  have h4 : NE B A := («lemma:NCdistinct» A B C h2).2.2.2.1
  have h5 : RA B A A := «lemma:ray4» B A A (Or.inr (Or.inl h3)) h4
  have h6 : BE C B D := «axiom:betweennesssymmetry» D B C h1
  have h7 : SU C B A A D := ⟨h5, h6⟩
  have h8 : NC C B A := («lemma:NCorder» A B C h2).2.2.2.2
  have h9 : CO D B C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h10 : CO C B D := («lemma:collinearorder» D B C h9).2.2.2.2
  have h11 : B = B := «cn:equalityreflexive» B
  have h12 : CO C B B := Or.inr (Or.inr (Or.inl h11))
  have h13 : NE D B := («lemma:betweennotequal» D B C h1).2.1
  have h14 : NC D B A := «lemma:NChelper» C B A D B h8 h10 h12 h13
  have h15 : NC A B D := («lemma:NCorder» D B A h14).2.2.2.2
  have h16 : EA A B D A B D := «lemma:equalanglesreflexive» A B D h15
  have h17 : EA C B A C B A := «lemma:equalanglesreflexive» C B A h8
  have h18 : RT C B A A B D := ⟨C, B, D, A, A, h7, h17, h16⟩
  exact h18

end Euclid
