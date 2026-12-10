import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_collinearright
import EuclidAuto.L_extension
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_ray4
import EuclidAuto.Prop14
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:righttogether» (G A B C : 𝕄) (h1 : RR G A B) (h2 : RR B A C) (h3 : OS G B A C) :
    (RT G A B B A C) ∧ (BE G A C) := by
  have h4 : RR B A G := «lemma:8.2» G A B h1
  obtain ⟨v1_X, h5'⟩ := id h4
  have h5 : NE A G := h5'.2.2.2
  obtain ⟨D, h7⟩ := «lemma:extension» G A G A (by bk) (by bk)
  obtain ⟨v2_X, h10'⟩ := id h1
  have h10 : NE A B := h10'.2.2.2
  have h11 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h10
  have h12 : SU G A B B D := ⟨h11, (show BE G A D by bk)⟩
  obtain ⟨v3_X, h13'⟩ := id h3
  have h13 : NC B A G := h13'.2.2
  have h16 : CO G A D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE G A D by bk)))))
  have h19 : RR D A B := «lemma:collinearright» G A B D h1 h16 (by bk)
  have h20 : RR B A D := «lemma:8.2» D A B h19
  have h21 : EA B A C B A D := «lemma:Euclid4» B A C B A D h2 h20
  have h22 : RT G A B B A C := ⟨G, A, D, B, B, h12, (show EA G A B G A B by bk), h21⟩
  have h23 : OS C B A G := «lemma:oppositesidesymmetric» G B A C h3
  have h24 : BE G A C := («proposition:14» G A B B C h22 h11 h23).2
  exact (show (RT G A B B A C) ∧ (BE G A C) by bk)

end Euclid
