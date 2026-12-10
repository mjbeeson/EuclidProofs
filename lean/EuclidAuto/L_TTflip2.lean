import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_extension
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTflip2» (A B C D E F G H : 𝕄) (h1 : TT A B C D E F G H) :
    TT A B C D H G F E := by
  obtain ⟨J, h2⟩ := id h1
  obtain ⟨K, h6⟩ := (show TG A B C D E J by bk)
  have h11 : NE G H := «axiom:nocollapse» F J G H (by bk) (by bk)
  obtain ⟨L, h15⟩ := «lemma:extension» H G F E (by bk) (by bk)
  have h21 : EE L H E J := «cn:sumofparts» L G E F H J (by bk) (by bk) (by bk) (by bk)
  have h22 : EE H L L H := «cn:equalityreverse» H L
  have h23 : EE H L E J := «lemma:congruencetransitive» H L L H E J h22 h21
  have h25 : LT H L A K := «lemma:lessthancongruence2» E J A K H L (by bk) (by bk)
  have h27 : TG A B C D H L := ⟨K, (show BE A B K by bk), (show EE B K C D by bk), h25⟩
  have h29 : TT A B C D H G F E := ⟨L, (show BE H G L by bk), (show EE G L F E by bk), h27⟩
  exact h29

end Euclid
