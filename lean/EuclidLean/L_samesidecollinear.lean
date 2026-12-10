import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_inequalitysymmetric

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:samesidecollinear» (P Q A B C : 𝕄) (h1 : SS P Q A B) (h2 : CO A B C) (h3 : NE A C) :
    SS P Q A C := by
  obtain ⟨r, p, q, h4⟩ := id h1
  have h5 : CO A B p := h4.1
  have h6 : CO A B q := h4.2.1
  have h7 : BE P p r := h4.2.2.1
  have h8 : BE Q q r := h4.2.2.2.1
  have h9 : NC A B P := h4.2.2.2.2.1
  have h10 : NC A B Q := h4.2.2.2.2.2
  have h11 : NE A B := («lemma:NCdistinct» A B Q h10).1
  have h12 : A = A := «cn:equalityreflexive» A
  have h13 : CO A B A := Or.inr (Or.inl h12)
  have h14 : NC A C P := «lemma:NChelper» A B P A C h9 h13 h2 h3
  have h15 : NC A C Q := «lemma:NChelper» A B Q A C h10 h13 h2 h3
  have h16 : CO B A p := («lemma:collinearorder» A B p h5).1
  have h17 : CO B A C := («lemma:collinearorder» A B C h2).1
  have h18 : NE B A := «lemma:inequalitysymmetric» A B h11
  have h19 : CO A C p := «lemma:collinear4» B A C p h17 h16 h18
  have h20 : CO B A q := («lemma:collinearorder» A B q h6).1
  have h21 : CO A C q := «lemma:collinear4» B A C q h17 h20 h18
  have h22 : SS P Q A C := ⟨r, p, q, h19, h21, h7, h8, h14, h15⟩
  exact h22

end Euclid
