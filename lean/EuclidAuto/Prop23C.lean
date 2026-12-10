import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_extension
import EuclidAuto.Prop23B
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:23C» (A B D C E P : 𝕄) (h1 : NE A B) (h2 : NC D C E) (h3 : NC A B P) :
    ∃ X Y, (RA A B Y) ∧ (EA X A Y D C E) ∧ (SS X P A B) := by
  have h7 : NE P A := by
    intro h4
    have h6 : CO A B P := Or.inr (Or.inl (show A = P by bk))
    exact nc_co_false h3 h6
  obtain ⟨Q, h8⟩ := «lemma:extension» P A P A h7 h7
  have h11 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h20 : NC A B Q := by
    have hf : (CO A B Q) → False := by
      intro h12
      have h13 : CO P A Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P A Q by bk)))))
      have h18 : CO A B P := «lemma:collinear4» Q A B P (by bk) (by bk) (by bk)
      exact nc_co_false (show NC A B P by bk) h18
    exact nc_of_not_co hf
  obtain ⟨F, G, h21⟩ := «proposition:23B» A B D C E Q h1 h2 h20
  obtain ⟨J, h25⟩ := (show OS F A B Q by bk)
  have h30 : SS F P A B := ⟨Q, J, A, (show CO A B J by bk), h11, (show BE F J Q by bk), (show BE P A Q by bk), (show NC A B F by bk), h3⟩
  exact ⟨F, G, (show (RA A B G) ∧ (EA F A G D C E) ∧ (SS F P A B) by bk)⟩

end Euclid
