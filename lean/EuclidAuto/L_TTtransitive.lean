import EuclidAuto.Basic
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_layoffunique
import EuclidAuto.L_lessthantransitive
import EuclidAuto.L_ray4
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTtransitive» (A B C D E F G H P Q R S : 𝕄) (h1 : TT A B C D E F G H) (h2 : TT E F G H P Q R S) :
    TT A B C D P Q R S := by
  obtain ⟨K, h3⟩ := id h1
  obtain ⟨J, h6⟩ := (show TG A B C D E K by bk)
  obtain ⟨L, h10⟩ := id h2
  obtain ⟨M, h14⟩ := (show TG E F G H P L by bk)
  have h19 : RA F K M := ⟨E, (show BE E F M by bk), (show BE E F K by bk)⟩
  have h20 : RA F K K := «lemma:ray4» F K K (Or.inr (Or.inl (show K = K by bk))) (by bk)
  have h24 : EE F K F M := «lemma:congruencetransitive» F K G H F M (by bk) (by bk)
  have h25 : K = M := «lemma:layoffunique» F K K M h20 h19 h24
  have h26 : LT P L E K := by have hr := (show LT P L E M by bk); subst h25; exact hr
  have h27 : LT P L A J := «lemma:lessthantransitive» P L E K A J h26 (by bk)
  have h28 : TG A B C D P L := ⟨J, (show BE A B J by bk), (show EE B J C D by bk), h27⟩
  have h29 : TT A B C D P Q R S := ⟨L, (show BE P Q L by bk), (show EE Q L R S by bk), h28⟩
  exact h29

end Euclid
