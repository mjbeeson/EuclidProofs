import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:cutsymmetric» (A B C D E : 𝕄) (h1 : CU A B C D E) :
    CU C D A B E := by
  have h2 : (BE A E B) ∧ (BE C E D) ∧ (NC A B C) ∧ (NC A B D) := h1
  have h8 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E B by bk)))))
  have h9 : CO C E D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C E D by bk)))))
  have h14 : CO A B A := Or.inr (Or.inl (show A = A by bk))
  have h15 : NC A E C := «lemma:NChelper» A B C A E (by bk) h14 (by bk) (by bk)
  have h18 : NC A E D := «lemma:NChelper» A B D A E (by bk) h14 (by bk) (by bk)
  have h23 : CO D E D := Or.inr (Or.inl (show D = D by bk))
  have h24 : NC D C A := «lemma:NChelper» D E A D C (by bk) h23 (by bk) (by bk)
  have h28 : CO B A B := Or.inr (Or.inl (show B = B by bk))
  have h31 : CO A E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h33 : CO C E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h37 : NC B E D := «lemma:NChelper» A E D B E h18 (by bk) h31 (by bk)
  have h39 : NC D C B := «lemma:NChelper» D E B D C (by bk) h23 (by bk) (by bk)
  have h42 : CU C D A B E := ⟨(show BE C E D by bk), (show BE A E B by bk), (show NC C D A by bk), (show NC C D B by bk)⟩
  exact h42

end Euclid
