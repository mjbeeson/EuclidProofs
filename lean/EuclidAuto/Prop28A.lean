import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_planeseparation
import EuclidAuto.Prop15
import EuclidAuto.Prop27
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:28A» (A G B C H D E : 𝕄) (h1 : BE A G B) (h2 : BE C H D) (h3 : BE E G H) (h4 : EA E G B G H D) (h5 : SS B D G H) :
    PR A B C D := by
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h7'⟩ := id h4
  have h7 : NC E G B := h7'.2.2.2.2.2.2.2
  have h9 : CO G H G := Or.inr (Or.inl (show G = G by bk))
  have h22 : NC G H A := by
    have hf : (CO G H A) → False := by
      intro h10
      have h12 : CO E G H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h16 : CO G A E := «lemma:collinear4» H G A E (by bk) (by bk) (by bk)
      have h18 : CO A G B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h20 : CO G E B := «lemma:collinear4» A G E B (by bk) h18 (by bk)
      exact nc_co_false h7 (show CO E G B by bk)
    exact nc_of_not_co hf
  have h23 : OS A G H B := ⟨G, h1, h9, h22⟩
  have h24 : OS B G H A := «lemma:oppositesidesymmetric» A G H B h23
  have h26 : EA E G B A G H := («proposition:15» E G H B A h3 (by bk) h7).1
  have h28 : EA A G H G H D := «lemma:equalanglestransitive» A G H E G B G H D (by bk) h4
  have h29 : OS D G H A := «lemma:planeseparation» D B G H A (by bk) h24
  have h30 : OS A G H D := «lemma:oppositesidesymmetric» D G H A h29
  have h31 : PR A B C D := «proposition:27» A G B C H D h1 h2 h28 h30
  exact h31

end Euclid
