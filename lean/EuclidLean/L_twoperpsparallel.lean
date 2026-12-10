import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_Euclid4
import EuclidLean.L_NCdistinct
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_extension
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_parallelflip
import EuclidLean.L_parallelsymmetric
import EuclidLean.L_ray4
import EuclidLean.L_rightangleNC
import EuclidLean.Prop28C

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twoperpsparallel» (A B C D : 𝕄) (h1 : RR A B C) (h2 : RR B C D) (h3 : SS A D B C) :
    PR A B C D := by
  have h4 : NC A B C := «lemma:rightangleNC» A B C h1
  have h5 : NE B C := («lemma:NCdistinct» A B C h4).2.1
  obtain ⟨E, h6⟩ := «lemma:extension» B C B C h5 h5
  have h7 : BE B C E := h6.1
  have h8 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
  have h9 : NE C E := («lemma:betweennotequal» B C E h7).1
  have h10 : NE E C := «lemma:inequalitysymmetric» C E h9
  have h11 : RR E C D := «lemma:collinearright» B C D E h2 h8 h10
  have h12 : RR D C E := «lemma:8.2» E C D h11
  have h13 : D = D := «cn:equalityreflexive» D
  have h14 : NC B C D := «lemma:rightangleNC» B C D h2
  have h15 : NE C D := («lemma:NCdistinct» B C D h14).2.1
  have h16 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl h13)) h15
  have h17 : SU B C D D E := ⟨h16, h7⟩
  have h18 : EA A B C B C D := «lemma:Euclid4» A B C B C D h1 h2
  have h19 : EA B C D D C E := «lemma:Euclid4» B C D D C E h2 h12
  have h20 : RT A B C B C D := ⟨B, C, E, D, D, h17, h18, h19⟩
  have h21 : PR B A C D := «proposition:28C» A B C D h20 h3
  have h22 : PR C D B A := «lemma:parallelsymmetric» B A C D h21
  have h23 : PR C D A B := («lemma:parallelflip» C D B A h22).2.1
  have h24 : PR A B C D := «lemma:parallelsymmetric» C D A B h23
  exact h24

end Euclid
