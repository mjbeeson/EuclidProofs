import EuclidAuto.Basic
import EuclidAuto.L_NChelper
import EuclidAuto.L_crossbar
import EuclidAuto.L_differenceofparts
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_fiveline
import EuclidAuto.L_layoff
import EuclidAuto.L_lessthanbetween
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumcongruence» (A B C D E F P Q R U V W : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA P Q R U V W) :
    AS A B C D E F U V W := by
  obtain ⟨X, h3⟩ := id h1
  obtain ⟨J, M, j, m, h7⟩ := id h2
  have h16 : TR P Q R := (show NC P Q R by bk)
  obtain ⟨K, h17⟩ := «lemma:crossbar» P Q R X J M h16 (by bk) (by bk) (by bk)
  have h22 : NE j m := «axiom:nocollapse» J M j m (by bk) (by bk)
  obtain ⟨k, h23⟩ := «lemma:layoff» j m J K h22 (by bk)
  have h27 : LT J K J M := ⟨K, (show BE J K M by bk), (show EE J K J K by bk)⟩
  have h29 : LT j k J M := «lemma:lessthancongruence2» J K J M j k h27 (by bk)
  have h30 : LT j k j m := «lemma:lessthancongruence» j k J M j m h29 (by bk)
  have h31 : RA j k m := «lemma:ray5» j m k (by bk)
  have h32 : BE j k m := «lemma:lessthanbetween» j k m h30 h31
  have h33 : EE K M k m := «lemma:differenceofparts» J K j k M m (by bk) (by bk) (by bk) h32
  have h34 : CO J K M := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE J K M by bk)))))
  have h37 : EE K Q k V := «lemma:fiveline» J K M j k m Q V h34 (by bk) h33 (by bk) (by bk) (by bk) (by bk)
  have h39 : NC P Q X := «lemma:equalanglesNC» A B C P Q X (by bk)
  have h40 : CO Q P J := «lemma:rayimpliescollinear» Q P J (by bk)
  have h43 : CO P Q Q := Or.inr (Or.inr (Or.inl (show Q = Q by bk)))
  have h44 : NE Q J := «lemma:raystrict» Q P J (by bk)
  have h46 : NC J Q X := «lemma:NChelper» P Q X J Q h39 (by bk) h43 (by bk)
  have h48 : CO Q X K := «lemma:rayimpliescollinear» Q X K (by bk)
  have h49 : CO Q X Q := Or.inr (Or.inl (show Q = Q by bk))
  have h50 : NE Q K := «lemma:raystrict» Q X K (by bk)
  have h51 : NC Q K J := «lemma:NChelper» Q X J Q K (by bk) h49 h48 h50
  have h54 : RA Q J J := «lemma:ray4» Q J J (Or.inr (Or.inl (show J = J by bk))) h44
  have h56 : RA Q K K := «lemma:ray4» Q K K (Or.inr (Or.inl (show K = K by bk))) h50
  have h57 : NE V j := «lemma:raystrict» V U j (by bk)
  have h59 : RA V j j := «lemma:ray4» V j j (Or.inr (Or.inl (show j = j by bk))) h57
  have h60 : NE V k := «axiom:nocollapse» Q K V k h50 (by bk)
  have h62 : RA V k k := «lemma:ray4» V k k (Or.inr (Or.inl (show k = k by bk))) h60
  have h63 : EA J Q K j V k := ⟨J, K, j, k, h54, h56, h59, h62, (show EE Q J V j by bk), (show EE Q K V k by bk), (show EE J K j k by bk), (show NC J Q K by bk)⟩
  have h64 : NC J Q R := «lemma:NChelper» P Q R J Q (by bk) (by bk) h43 (by bk)
  have h66 : CO Q R M := «lemma:rayimpliescollinear» Q R M (by bk)
  have h67 : CO Q R Q := Or.inr (Or.inl (show Q = Q by bk))
  have h68 : NE Q M := «lemma:raystrict» Q R M (by bk)
  have h69 : NC Q M J := «lemma:NChelper» Q R J Q M (by bk) h67 h66 h68
  have h74 : CO J M M := Or.inr (Or.inr (Or.inl (show M = M by bk)))
  have h76 : NC K M Q := «lemma:NChelper» J M Q K M (by bk) (by bk) h74 (by bk)
  have h80 : RA Q M M := «lemma:ray4» Q M M (Or.inr (Or.inl (show M = M by bk))) h68
  have h81 : NE V m := «axiom:nocollapse» Q M V m h68 (by bk)
  have h83 : RA V m m := «lemma:ray4» V m m (Or.inr (Or.inl (show m = m by bk))) h81
  have h84 : EA K Q M k V m := ⟨K, M, k, m, h56, h80, h62, h83, (show EE Q K V k by bk), (show EE Q M V m by bk), h33, (show NC K Q M by bk)⟩
  have h85 : NC U V W := «lemma:equalanglesNC» P Q R U V W h2
  have h86 : CO V U j := «lemma:rayimpliescollinear» V U j (by bk)
  have h89 : CO U V V := Or.inr (Or.inr (Or.inl (show V = V by bk)))
  have h91 : NC j V W := «lemma:NChelper» U V W j V h85 (by bk) h89 (by bk)
  have h93 : CO V W m := «lemma:rayimpliescollinear» V W m (by bk)
  have h94 : CO V W V := Or.inr (Or.inl (show V = V by bk))
  have h95 : NC V m j := «lemma:NChelper» V W j V m (by bk) h94 h93 h81
  have h97 : TR j V m := (show NC j V m by bk)
  have h98 : RA V j U := «lemma:ray5» V U j (by bk)
  have h99 : RA V m W := «lemma:ray5» V W m (by bk)
  obtain ⟨Z, h100⟩ := «lemma:crossbar» j V m k U W h97 h32 h98 h99
  have h103 : EA A B C J Q K := «lemma:equalangleshelper» A B C P Q X J K (by bk) (by bk) (by bk)
  have h104 : EA A B C j V k := «lemma:equalanglestransitive» A B C J Q K j V k h103 h63
  have h105 : EA A B C U V Z := «lemma:equalangleshelper» A B C j V k U Z h104 h98 (by bk)
  have h106 : EA D E F K Q M := «lemma:equalangleshelper» D E F X Q R K M (by bk) (by bk) (by bk)
  have h107 : EA D E F k V m := «lemma:equalanglestransitive» D E F K Q M k V m h106 h84
  have h108 : EA D E F Z V W := «lemma:equalangleshelper» D E F k V m Z W h107 (by bk) h99
  have h109 : AS A B C D E F U V W := ⟨Z, h105, h108, (show BE U Z W by bk)⟩
  exact h109

end Euclid
