import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_planeseparation
import EuclidLean.L_samesidesymmetric
import EuclidLean.Prop15
import EuclidLean.Prop27

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28A» (A G B C H D E : 𝕄) (h1 : BE A G B) (h2 : BE C H D) (h3 : BE E G H) (h4 : EA E G B G H D) (h5 : SS B D G H) :
    PR A B C D := by
  have h6 : SS D B G H := («lemma:samesidesymmetric» B D G H h5).1
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h7'⟩ := id h4
  have h7 : NC E G B := h7'.2.2.2.2.2.2.2
  have h8 : G = G := «cn:equalityreflexive» G
  have h9 : CO G H G := Or.inr (Or.inl h8)
  have h22 : NC G H A := by
    have hf : (CO G H A) → False := by
      intro h10
      have h11 : CO H G A := («lemma:collinearorder» G H A h10).1
      have h12 : CO E G H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h13 : CO H G E := («lemma:collinearorder» E G H h12).2.2.2.2
      have h14 : NE G H := («lemma:betweennotequal» E G H h3).1
      have h15 : NE H G := «lemma:inequalitysymmetric» G H h14
      have h16 : CO G A E := «lemma:collinear4» H G A E h11 h13 h15
      have h17 : CO A G E := («lemma:collinearorder» G A E h16).1
      have h18 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h19 : NE A G := («lemma:betweennotequal» A G B h1).2.1
      have h20 : CO G E B := «lemma:collinear4» A G E B h17 h18 h19
      have h21 : CO E G B := («lemma:collinearorder» G E B h20).1
      exact nc_co_false h7 h21
    exact nc_of_not_co hf
  have h23 : OS A G H B := ⟨G, h1, h9, h22⟩
  have h24 : OS B G H A := «lemma:oppositesidesymmetric» A G H B h23
  have h25 : BE B G A := «axiom:betweennesssymmetry» A G B h1
  have h26 : EA E G B A G H := («proposition:15» E G H B A h3 h25 h7).1
  have h27 : EA A G H E G B := «lemma:equalanglessymmetric» E G B A G H h26
  have h28 : EA A G H G H D := «lemma:equalanglestransitive» A G H E G B G H D h27 h4
  have h29 : OS D G H A := «lemma:planeseparation» D B G H A h6 h24
  have h30 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h29
  have h31 : PR A B C D := «proposition:27» A G B C H D h1 h2 h28 h30
  exact h31

end Euclid
