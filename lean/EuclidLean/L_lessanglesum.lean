import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_angleorderNC
import EuclidLean.L_betweennotequal
import EuclidLean.L_crossbar2
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglesreflexive
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_ray4
import EuclidLean.L_ray5

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:lessanglesum» (H G A P : 𝕄) (h1 : AO H G A H G P) (h2 : SS A P G H) :
    AS H G A A G P H G P := by
  have h3 : NC H G A := («lemma:angleorderNC» H G A H G P h1).1
  have h4 : NC H G P := («lemma:angleorderNC» H G A H G P h1).2
  have h5 : NE G H := («lemma:NCdistinct» H G P h4).2.2.2.1
  have h6 : NE G P := («lemma:NCdistinct» H G P h4).2.1
  have h7 : H = H := «cn:equalityreflexive» H
  have h8 : (BE G H H) ∨ (H = H) ∨ (BE G H H) := Or.inr (Or.inl h7)
  have h9 : RA G H H := «lemma:ray4» G H H (Or.inr (Or.inl h7)) h5
  have h10 : P = P := «cn:equalityreflexive» P
  have h11 : (BE G P P) ∨ (P = P) ∨ (BE G P P) := Or.inr (Or.inl h10)
  have h12 : RA G P P := «lemma:ray4» G P P (Or.inr (Or.inl h10)) h6
  obtain ⟨X, h13⟩ := «lemma:crossbar2» H G A P H P h1 h2 h9 h12
  have h14 : BE P X H := h13.1
  have h15 : RA G A X := h13.2
  have h16 : BE H X P := «axiom:betweennesssymmetry» P X H h14
  have h17 : EA H G A H G A := «lemma:equalanglesreflexive» H G A h3
  have h18 : EA H G A H G X := «lemma:equalangleshelper» H G A H G A H X h17 h9 h15
  have h19 : NC P H G := («lemma:NCorder» H G P h4).2.2.1
  have h20 : CO P H X := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h14)))))
  have h21 : CO P H P := Or.inr (Or.inl h10)
  have h22 : NE P X := («lemma:betweennotequal» P X H h14).2.1
  have h23 : NE X P := «lemma:inequalitysymmetric» P X h22
  have h24 : NC X P G := «lemma:NChelper» P H G X P h19 h20 h21 h23
  have h25 : NC X G P := («lemma:NCorder» X P G h24).2.2.2.1
  have h26 : EA X G P X G P := «lemma:equalanglesreflexive» X G P h25
  have h27 : RA G X A := «lemma:ray5» G A X h15
  have h28 : EA X G P A G P := «lemma:equalangleshelper» X G P X G P A P h26 h27 h12
  have h29 : EA A G P X G P := «lemma:equalanglessymmetric» X G P A G P h28
  have h30 : AS H G A A G P H G P := ⟨X, h18, h29, h16⟩
  exact h30

end Euclid
