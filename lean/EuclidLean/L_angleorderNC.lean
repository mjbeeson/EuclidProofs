import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray2
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleorderNC» (A B C D E F : 𝕄) (h1 : AO A B C D E F) :
    (NC A B C) ∧ (NC D E F) := by
  obtain ⟨P, Q, R, h2⟩ := id h1
  have h3 : BE P Q R := h2.1
  have h4 : RA E D P := h2.2.1
  have h5 : RA E F R := h2.2.2.1
  have h6 : EA A B C D E Q := h2.2.2.2
  have h7 : EA D E Q A B C := «lemma:equalanglessymmetric» A B C D E Q h6
  have h8 : NC A B C := «lemma:equalanglesNC» D E Q A B C h7
  have h9 : EA D E Q A B C := «lemma:equalanglessymmetric» A B C D E Q h6
  have h10 : NC D E Q := «lemma:equalanglesNC» A B C D E Q h6
  have h11 : NC E D Q := («lemma:NCorder» D E Q h10).1
  have h12 : CO E D P := «lemma:rayimpliescollinear» E D P h4
  have h13 : D = D := «cn:equalityreflexive» D
  have h14 : CO E D D := Or.inr (Or.inr (Or.inl h13))
  have h15 : NE E P := «lemma:raystrict» E D P h4
  have h16 : E = E := «cn:equalityreflexive» E
  have h17 : CO E D E := Or.inr (Or.inl h16)
  have h18 : NC E D Q := h11
  have h19 : NC E P Q := «lemma:NChelper» E D Q E P h18 h17 h12 h15
  have h20 : NC P Q E := («lemma:NCorder» E P Q h19).2.1
  have h21 : CO P Q R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
  have h22 : P = P := «cn:equalityreflexive» P
  have h23 : CO P Q P := Or.inr (Or.inl h22)
  have h24 : NE P R := («lemma:betweennotequal» P Q R h3).2.2
  have h25 : NC P R E := «lemma:NChelper» P Q E P R h20 h23 h21 h24
  have h26 : NC E R P := («lemma:NCorder» P R E h25).2.2.2.2
  have h27 : CO E F R := «lemma:rayimpliescollinear» E F R h5
  have h28 : CO E R F := («lemma:collinearorder» E F R h27).2.2.2.1
  have h29 : E = E := «cn:equalityreflexive» E
  have h30 : CO E R E := Or.inr (Or.inl h29)
  have h31 : NE E F := «lemma:ray2» E F R h5
  have h32 : NC E F P := «lemma:NChelper» E R P E F h26 h30 h28 h31
  have h33 : NC E P F := («lemma:NCorder» E F P h32).2.2.2.1
  have h34 : CO E P D := («lemma:collinearorder» E D P h12).2.2.2.1
  have h35 : CO E P E := Or.inr (Or.inl h29)
  have h36 : NE D E := («lemma:NCdistinct» D E Q h10).1
  have h37 : NE E D := «lemma:inequalitysymmetric» D E h36
  have h38 : NC E D F := «lemma:NChelper» E P F E D h33 h35 h34 h37
  have h39 : NC D E F := («lemma:NCorder» E D F h38).1
  have h40 : NC A B C := h8
  have h41 : (NC A B C) ∧ (NC D E F) := ⟨h8, h39⟩
  exact h41

end Euclid
