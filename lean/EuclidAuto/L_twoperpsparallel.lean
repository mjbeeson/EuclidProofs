import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_collinearright
import EuclidAuto.L_extension
import EuclidAuto.L_ray4
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop28C
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:twoperpsparallel» (A B C D : 𝕄) (h1 : RR A B C) (h2 : RR B C D) (h3 : SS A D B C) :
    PR A B C D := by
  have h4 : NC A B C := «lemma:rightangleNC» A B C h1
  obtain ⟨E, h6⟩ := «lemma:extension» B C B C (by bk) (by bk)
  have h8 : CO B C E := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE B C E by bk)))))
  have h11 : RR E C D := «lemma:collinearright» B C D E h2 h8 (by bk)
  have h12 : RR D C E := «lemma:8.2» E C D h11
  have h14 : NC B C D := «lemma:rightangleNC» B C D h2
  have h16 : RA C D D := «lemma:ray4» C D D (Or.inr (Or.inl (show D = D by bk))) (by bk)
  have h17 : SU B C D D E := ⟨h16, (show BE B C E by bk)⟩
  have h18 : EA A B C B C D := «lemma:Euclid4» A B C B C D h1 h2
  have h19 : EA B C D D C E := «lemma:Euclid4» B C D D C E h2 h12
  have h20 : RT A B C B C D := ⟨B, C, E, D, D, h17, h18, h19⟩
  have h21 : PR B A C D := «proposition:28C» A B C D h20 h3
  exact (show PR A B C D by bk)

end Euclid
