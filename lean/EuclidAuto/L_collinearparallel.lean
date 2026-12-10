import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:collinearparallel» (A B c d C : 𝕄) (h1 : PR A B c d) (h2 : CO c d C) (h3 : NE C d) :
    PR A B C d := by
  obtain ⟨a, b, p, q, R, h4⟩ := id h1
  have h16 : CO d C p := «lemma:collinear4» c d C p h2 (by bk) (by bk)
  have h18 : CO d C q := «lemma:collinear4» c d C q h2 (by bk) (by bk)
  have h29 : ¬(ME A B C d) := by
    intro h20
    obtain ⟨E, h21⟩ := id h20
    have h25 : CO d E c := «lemma:collinear4» C d E c (by bk) (by bk) h3
    have h28 : ME A B c d := ⟨E, (show NE A B by bk), (show NE c d by bk), (show CO A B E by bk), (show CO c d E by bk)⟩
    exact (show ¬(ME A B c d) by bk) h28
  have h31 : PR A B C d := ⟨a, b, p, q, R, (show NE A B by bk), h3, (show CO A B a by bk), (show CO A B b by bk), (show NE a b by bk), (show CO C d p by bk), (show CO C d q by bk), (show NE p q by bk), h29, (show BE a R q by bk), (show BE p R b by bk)⟩
  exact h31

end Euclid
