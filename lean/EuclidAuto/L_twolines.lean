import EuclidAuto.Basic
import EuclidAuto.L_collinear1
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twolines» (A B C D E F : 𝕄) (h1 : CU A B C D E) (h2 : CU A B C D F) (h3 : NC B C D) :
    E = F := by
  have h4 : (BE A E B) ∧ (BE C E D) ∧ (NC A B C) ∧ (NC A B D) := h1
  have h6 : (BE A F B) ∧ (BE C F D) ∧ (NC A B C) ∧ (NC A B D) := h2
  have h8 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E B by bk)))))
  have h10 : CO A F B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A F B by bk)))))
  have h14 : CO B E F := «lemma:collinear4» A B E F (by bk) (by bk) (by bk)
  have h17 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C E D by bk)))))
  have h19 : CO C F D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C F D by bk)))))
  have h25 : CO D E F := «lemma:collinear4» C D E F (by bk) (by bk) (by bk)
  have h28 : CO D C E := «lemma:collinear1» C D E (by bk)
  have h29 : CO D C F := «lemma:collinear1» C D F (by bk)
  have h32 : CO C E F := «lemma:collinear4» D C E F h28 h29 (by bk)
  have h46 : E = F := by
    have hf : (NE E F) → False := by
      intro h37
      have h38 : CO F B C := «lemma:collinear4» E F B C (by bk) (by bk) h37
      have h39 : CO F B D := «lemma:collinear4» E F B D (by bk) (by bk) h37
      have h44 : NE F B := by
        intro h40
        have h41 : CO F C D := Or.inr (Or.inr (Or.inr (Or.inl (show BE C F D by bk))))
        have h42 : CO B C D := by subst h40; exact h41
        exact nc_co_false (show NC B C D by bk) h42
      have h45 : CO B C D := «lemma:collinear4» F B C D h38 h39 h44
      exact nc_co_false h3 h45
    exact Classical.byContradiction hf
  exact h46

end Euclid
