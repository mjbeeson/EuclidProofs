import EuclidAuto.Basic
import EuclidAuto.L_TGflip
import EuclidAuto.L_TGsymmetric
import EuclidAuto.L_ray4
import EuclidAuto.Prop20
import EuclidAuto.Prop22
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:23» (A B D C E : 𝕄) (h1 : NE A B) (h2 : NC D C E) :
    ∃ X Y, (RA A B Y) ∧ (EA X A Y D C E) := by
  have h5 : NC E C D := by
    have hf : (CO E C D) → False := by
      intro h3
      exact nc_co_false h2 (show CO D C E by bk)
    exact nc_of_not_co hf
  have h8 : NC C E D := by
    have hf : (CO C E D) → False := by
      intro h6
      exact nc_co_false h2 (show CO D C E by bk)
    exact nc_of_not_co hf
  have h9 : TR D C E := h2
  have h10 : TR C E D := h8
  have h11 : TR E C D := h5
  have h12 : TG C D D E C E := «proposition:20» D C E h9
  have h13 : TG C E E D C D := «proposition:20» E C D h11
  have h14 : TG E C C D E D := «proposition:20» C E D h10
  have h15 : TG C D E C E D := «lemma:TGsymmetric» E C C D E D h14
  have h16 : TG C D D E E C := («lemma:TGflip» C D D E C E h12).2
  have h17 : TG D E C D E C := «lemma:TGsymmetric» C D D E E C h16
  have h18 : TG E D C D E C := («lemma:TGflip» D E C D E C h17).1
  have h19 : TG C D E D E C := «lemma:TGsymmetric» E D C D E C h18
  have h20 : TG E C E D C D := («lemma:TGflip» C E E D C D h13).1
  obtain ⟨G, F, h21⟩ := «proposition:22» C D E C E D A B h15 h19 h20 h1
  have h35 : NE C E := by
    intro h33
    have h34 : CO D C E := Or.inr (Or.inr (Or.inl h33))
    exact nc_co_false h2 h34
  have h39 : NE C D := by
    intro h36
    have h37 : CO C D E := Or.inl h36
    exact nc_co_false h2 (show CO D C E by bk)
  have h40 : RA C E E := «lemma:ray4» C E E (Or.inr (Or.inl (show E = E by bk))) h35
  have h41 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) h39
  have h45 : NC F A G := by
    have hf : (CO F A G) → False := by
      intro h42
      have h44 : NC A G F := (show TR A G F by bk)
      exact nc_co_false h44 (show CO A G F by bk)
    exact nc_of_not_co hf
  have h49 : NE A F := by
    intro h46
    have h47 : CO A F G := Or.inl h46
    exact nc_co_false h45 (show CO F A G by bk)
  have h50 : RA A F F := «lemma:ray4» A F F (Or.inr (Or.inl (show F = F by bk))) h49
  have h54 : NE A G := by
    intro h51
    have h52 : CO A G F := Or.inl h51
    exact nc_co_false h45 (show CO F A G by bk)
  have h55 : RA A G G := «lemma:ray4» A G G (Or.inr (Or.inl (show G = G by bk))) h54
  have h56 : EA F A G D C E := ⟨F, G, D, E, h50, h55, h41, h40, (show EE A F C D by bk), (show EE A G C E by bk), (show EE F G D E by bk), h45⟩
  exact ⟨F, G, (show (RA A B G) ∧ (EA F A G D C E) by bk)⟩

end Euclid
