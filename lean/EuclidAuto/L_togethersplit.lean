import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_extension
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray3
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:togethersplit» (A B C D : 𝕄) (h1 : TG A B B C A C) (h2 : EE A B A D) (h3 : BE A D C) (h4 : NE A B) :
    LT D C B C := by
  obtain ⟨X, h11⟩ := «lemma:extension» A B D C h4 (by bk)
  have h14 : EE A X A C := «cn:sumofparts» A B A D X C h2 (by bk) (by bk) h3
  obtain ⟨Y, h15⟩ := id h1
  have h20 : LT A X A Y := «lemma:lessthancongruence2» A C A Y A X (by bk) (by bk)
  have h21 : RA A B X := «lemma:ray4» A X B (Or.inr (Or.inr ((show BE A B X by bk)))) h4
  have h22 : RA A B Y := «lemma:ray4» A Y B (Or.inr (Or.inr ((show BE A B Y by bk)))) h4
  have h23 : RA A X Y := «lemma:ray3» A B X Y h21 h22
  have h24 : BE A X Y := «lemma:lessthanbetween» A X Y h20 h23
  have h25 : BE B X Y := «lemma:3.6a» A B X Y (by bk) h24
  have h27 : LT B X B Y := ⟨X, h25, (show EE B X B X by bk)⟩
  have h28 : LT D C B Y := «lemma:lessthancongruence2» B X B Y D C h27 (by bk)
  have h29 : LT D C B C := «lemma:lessthancongruence» D C B Y B C h28 (by bk)
  exact h29

end Euclid
