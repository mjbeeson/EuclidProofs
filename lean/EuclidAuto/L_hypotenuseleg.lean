import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_Euclid4
import EuclidAuto.L_altitudebisectsbase
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_rightangleNC
import EuclidAuto.Prop04
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:hypotenuseleg» (A B C a b c : 𝕄) (h1 : RR A B C) (h2 : RR a b c) (h3 : EE A C a c) (h4 : EE A B a b) :
    EE B C b c := by
  have h5 : NC A B C := «lemma:rightangleNC» A B C h1
  have h6 : NC a b c := «lemma:rightangleNC» a b c h2
  obtain ⟨H, h9⟩ := «lemma:extension» C B b c (by bk) (by bk)
  have h12 : RR C B A := «lemma:8.2» A B C h1
  have h13 : CO C B H := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE C B H by bk)))))
  have h16 : RR H B A := «lemma:collinearright» C B A H h12 h13 (by bk)
  have h17 : RR A B H := «lemma:8.2» H B A h16
  have h18 : EA A B H a b c := «lemma:Euclid4» A B H a b c h17 h2
  have h20 : EE A H a c := («proposition:04» B A b a H c (by bk) (by bk) h18).1
  have h22 : EE A C A H := «lemma:congruencetransitive» A C a c A H h3 (by bk)
  have h24 : MI C B H := «lemma:altitudebisectsbase» C B H A (by bk) (by bk) h12
  have h25 : EE C B B H := h24.2
  have h27 : EE B C b c := «lemma:congruencetransitive» B C B H b c (by bk) (by bk)
  exact h27

end Euclid
