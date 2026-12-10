import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_doublereverse
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_ray4
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop10
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:09» (B A C : 𝕄) (h1 : NC B A C) :
    ∃ X, (EA B A X X A C) ∧ (IA B A C X) := by
  have h5 : NE A B := by
    intro h2
    have h4 : CO B A C := Or.inl (show B = A by bk)
    exact nc_co_false h1 h4
  have h8 : NE A C := by
    intro h6
    have h7 : CO B A C := Or.inr (Or.inr (Or.inl h6))
    exact nc_co_false h1 h7
  obtain ⟨E, h9⟩ := «lemma:layoff» A C A B h8 h5
  have h21 : NE B E := by
    intro h12
    have h13 : CO A B E := Or.inr (Or.inr (Or.inl h12))
    have h14 : CO A C E := «lemma:rayimpliescollinear» A C E (by bk)
    have h17 : NE A E := «lemma:raystrict» A C E (by bk)
    have h19 : CO A B C := «lemma:collinear4» E A B C (by bk) (by bk) (by bk)
    exact nc_co_false h1 (show CO B A C by bk)
  obtain ⟨F, h22⟩ := «proposition:10» B E h21
  have h29 : EE E F B F := («lemma:doublereverse» F B F E (by bk)).1
  have h45 : NC B A F := by
    have hf : (CO B A F) → False := by
      intro h31
      have h32 : CO B F E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B F E by bk)))))
      have h37 : CO B E A := «lemma:collinear4» F B E A (by bk) (by bk) (by bk)
      have h38 : CO A C E := «lemma:rayimpliescollinear» A C E (by bk)
      have h41 : NE A E := «lemma:raystrict» A C E (by bk)
      have h43 : CO A B C := «lemma:collinear4» E A B C (by bk) (by bk) (by bk)
      exact nc_co_false h1 (show CO B A C by bk)
    exact nc_of_not_co hf
  have h46 : RA A B B := «lemma:ray4» A B B (Or.inr (Or.inl (show B = B by bk))) h5
  have h49 : NE A F := by
    intro h47
    have h48 : CO B A F := Or.inr (Or.inr (Or.inl h47))
    exact nc_co_false h45 h48
  have h50 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl (show F = F by bk))) h49
  have h52 : EA B A F C A F := ⟨B, F, E, F, h46, h50, (show RA A C E by bk), h50, (show EE A B A E by bk), (show EE A F A F by bk), (show EE B F E F by bk), h45⟩
  obtain ⟨v1_U, v2_V, v3_u, v4_v, h54'⟩ := (show EA C A F B A F by bk)
  have h54 : NC C A F := h54'.2.2.2.2.2.2.2
  have h56 : EA B A F F A C := «lemma:equalanglestransitive» B A F C A F F A C h52 (by bk)
  have h57 : IA B A C F := ⟨B, E, h46, (show RA A C E by bk), (show BE B F E by bk)⟩
  exact ⟨F, (show (EA B A F F A C) ∧ (IA B A C F) by bk)⟩

end Euclid
