import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_collinear4
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.Prop31short
import EuclidAuto.Prop38
import EuclidAuto.Prop39
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:40» (B C H E A D : 𝕄) (h1 : EE B C H E) (h2 : ET A B C D H E) (h3 : TR A B C) (h4 : TR D H E) (h5 : CO B C H) (h6 : CO B C E) (h7 : SS A D B C) (h8 : NE A D) :
    PR A D B C := by
  have h9 : NC D H E := h4
  obtain ⟨R, h12⟩ := «lemma:extension» E H E H (by bk) (by bk)
  have h16 : CO R H E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE R H E by bk)))))
  have h19 : CO H E E := Or.inr (Or.inr (Or.inl (show E = E by bk)))
  have h21 : NC R E D := «lemma:NChelper» H E D R E (by bk) (by bk) h19 (by bk)
  obtain ⟨P, Q, M, h22⟩ := «proposition:31short» R H E D (by bk) h21
  have h26 : PR P Q H E := «lemma:collinearparallel» P Q R E H (by bk) (by bk) (by bk)
  have h27 : CO P D Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P D Q by bk)))))
  have h32 : NC A B C := h3
  have h35 : CO B H E := «lemma:collinear4» C B H E (by bk) (by bk) (by bk)
  have h39 : CO C H E := «lemma:collinear4» B C H E (by bk) (by bk) (by bk)
  have h41 : ET D H E D B C := «proposition:38» P Q H E D D B C h26 (by bk) (by bk) (by bk) (by bk) (by bk)
  have h42 : ET A B C D B C := «axiom:ETtransitive» A B C D H E D B C h2 h41
  have h47 : NC B C D := «lemma:NChelper» H E D B C (by bk) (by bk) (by bk) (by bk)
  have h49 : TR D B C := (show NC D B C by bk)
  have h50 : PR A D B C := «proposition:39» A B C D h3 h49 h7 h42 h8
  exact h50

end Euclid
