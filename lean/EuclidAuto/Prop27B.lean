import EuclidAuto.Basic
import EuclidAuto.L_angledistinct
import EuclidAuto.L_collinearparallel
import EuclidAuto.L_extension
import EuclidAuto.Prop27
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:27B» (A E F D : 𝕄) (h1 : EA A E F E F D) (h2 : OS A E F D) :
    PR A E F D := by
  have h3 : NE A E := («lemma:angledistinct» A E F E F D h1).1
  obtain ⟨B, h4⟩ := «lemma:extension» A E A E h3 h3
  have h6 : NE F D := («lemma:angledistinct» A E F E F D h1).2.2.2.2.1
  obtain ⟨C, h8⟩ := «lemma:extension» D F F D (by bk) h6
  have h11 : PR A B C D := «proposition:27» A E B C F D (by bk) (by bk) h1 h2
  have h12 : CO D F C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE D F C by bk)))))
  have h14 : PR A B F D := «lemma:collinearparallel» A B C D F h11 (by bk) h6
  have h17 : CO A E B := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A E B by bk)))))
  have h21 : PR F D E A := «lemma:collinearparallel» F D B A E (by bk) (by bk) (by bk)
  exact (show PR A E F D by bk)

end Euclid
