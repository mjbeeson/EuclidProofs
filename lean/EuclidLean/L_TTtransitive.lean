import EuclidLean.Basic
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_layoffunique
import EuclidLean.L_lessthantransitive
import EuclidLean.L_ray4

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:TTtransitive» (A B C D E F G H P Q R S : 𝕄) (h1 : TT A B C D E F G H) (h2 : TT E F G H P Q R S) :
    TT A B C D P Q R S := by
  obtain ⟨K, h3⟩ := id h1
  have h4 : BE E F K := h3.1
  have h5 : TG A B C D E K := h3.2.2
  obtain ⟨J, h6⟩ := id h5
  have h7 : BE A B J := h6.1
  have h8 : EE B J C D := h6.2.1
  have h9 : LT E K A J := h6.2.2
  obtain ⟨L, h10⟩ := id h2
  have h11 : BE P Q L := h10.1
  have h12 : EE Q L R S := h10.2.1
  have h13 : TG E F G H P L := h10.2.2
  obtain ⟨M, h14⟩ := id h13
  have h15 : BE E F M := h14.1
  have h16 : LT P L E M := h14.2.2
  have h17 : K = K := «cn:equalityreflexive» K
  have h18 : NE F K := («lemma:betweennotequal» E F K h4).1
  have h19 : RA F K M := ⟨E, h15, h4⟩
  have h20 : RA F K K := «lemma:ray4» F K K (Or.inr (Or.inl h17)) h18
  have h21 : EE F K G H := h3.2.1
  have h22 : EE F M G H := h14.2.1
  have h23 : EE G H F M := «lemma:congruencesymmetric» F M G H h22
  have h24 : EE F K F M := «lemma:congruencetransitive» F K G H F M h21 h23
  have h25 : K = M := «lemma:layoffunique» F K K M h20 h19 h24
  have h26 : LT P L E K := by subst h25; exact h16
  have h27 : LT P L A J := «lemma:lessthantransitive» P L E K A J h26 h9
  have h28 : TG A B C D P L := ⟨J, h7, h8, h27⟩
  have h29 : TT A B C D P Q R S := ⟨L, h11, h12, h28⟩
  exact h29

end Euclid
