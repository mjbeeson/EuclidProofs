import EuclidAuto.Basic
import EuclidAuto.L_NCdistinct
import EuclidAuto.L_betweennotequal
import EuclidAuto.L_congruenceflip
import EuclidAuto.L_congruencesymmetric
import EuclidAuto.L_differenceofparts
import EuclidAuto.Prop01

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:02» (A B C : 𝕄) (h1 : NE A B) (h2 : NE B C) :
    ∃ X, EE A X B C := by
  obtain ⟨D, h3⟩ := «proposition:01» A B h1
  have h4 : EL A B D := h3.1
  have h5 : TR A B D := h3.2
  have h6 : EE A B B D := h4.1
  have h7 : EE B D A B := «lemma:congruencesymmetric» A B B D h6
  have h8 : EE B D B A := («lemma:congruenceflip» B D A B h7).2.2
  have h9 : EE B D D A := h4.2
  have h10 : NC A B D := h5
  have h11 : B = B := «cn:equalityreflexive» B
  obtain ⟨J, h12⟩ := «postulate:Euclid3» B C h2
  have h13 : IC B J := ⟨B, B, C, h12, Or.inl h11⟩
  have h14 : NE D B := («lemma:NCdistinct» A B D h10).2.2.2.2.1
  obtain ⟨P, G, h15⟩ := «postulate:line-circle» J B B C B D h12 h13 h14
  have h16 : BE D B G := h15.2.1
  have h17 : ON G J := h15.2.2.2.1
  have h18 : NE D G := («lemma:betweennotequal» D B G h16).2.2
  obtain ⟨R, h19⟩ := «postulate:Euclid3» D G h18
  have h20 : EE B G B C := «axiom:circle-center-radius» J B B C G h12 h17
  have h21 : EE B C B G := «lemma:congruencesymmetric» B G B C h20
  have h22 : D = D := «cn:equalityreflexive» D
  have h23 : EE D B D A := («lemma:congruenceflip» B D D A h9).2.1
  have h24 : EE D A B D := «lemma:congruencesymmetric» B D D A h9
  have h25 : EE D A D B := («lemma:congruenceflip» D A B D h24).2.2
  have h26 : EE D G D G := «cn:congruencereflexive» D G
  have h27 : LT D A D G := ⟨B, h16, h23⟩
  have h28 : IC A R := ⟨D, D, G, h19, Or.inr (h27)⟩
  have h29 : NE D A := («lemma:NCdistinct» A B D h10).2.2.2.2.2
  obtain ⟨Q, L, h30⟩ := «postulate:line-circle» R D D G A D h19 h28 h29
  have h31 : BE D A L := h30.2.1
  have h32 : ON L R := h30.2.2.2.1
  have h33 : EE D L D G := «axiom:circle-center-radius» R D D G L h19 h32
  have h34 : EE D B D B := «cn:congruencereflexive» D B
  have h35 : EE D B D A := «lemma:congruencesymmetric» D A D B h25
  have h36 : EE D G D L := «lemma:congruencesymmetric» D L D G h33
  have h37 : EE B G A L := «lemma:differenceofparts» D B D A G L h35 h36 h16 h31
  have h38 : EE A L B C := «cn:congruencetransitive» B G A L B C h37 h20
  exact ⟨L, h38⟩

end Euclid
