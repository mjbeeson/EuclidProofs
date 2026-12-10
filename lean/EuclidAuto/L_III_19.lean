import EuclidAuto.Basic
import EuclidAuto.L_III_18
import EuclidAuto.L_collinear5
import EuclidAuto.L_collinearright
import EuclidAuto.L_erectedperpendicularunique3
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.19» (J F P Q D E C A : 𝕄) (h1 : CI J F P Q) (h2 : TA D E J C) (h3 : PA A C D E C) :
    CO F A C := by
  have h4 : PA F C D E C := «lemma:III.18» J F P Q D E C h1 h2
  obtain ⟨H, R, S, X, h5⟩ := id h2
  obtain ⟨U, h9⟩ := id h4
  obtain ⟨V, h13⟩ := id h3
  have h17 : CO D E D := Or.inr (Or.inl (show D = D by bk))
  have h18 : CO U C D := «lemma:collinear5» D E U C D (by bk) (by bk) (by bk) h17
  have h19 : CO V C D := «lemma:collinear5» D E V C D (by bk) (by bk) (by bk) h17
  have h20 : RR D C F := «lemma:collinearright» U C F D (by bk) h18 (by bk)
  have h21 : RR D C A := «lemma:collinearright» V C A D (by bk) h19 (by bk)
  have h22 : CO C F A := «lemma:erectedperpendicularunique3» D C F A h20 h21
  exact (show CO F A C by bk)

end Euclid
