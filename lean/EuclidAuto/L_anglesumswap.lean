import EuclidAuto.Basic
import EuclidAuto.L_anglesumcongruence
import EuclidAuto.L_collinear5
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:anglesumswap» (A B C D E F U V W : 𝕄) (h1 : AS A B C D E F U V W) :
    AS D E F A B C U V W := by
  obtain ⟨X, h2⟩ := id h1
  have h7 : NC A B C := «lemma:equalanglesNC» U V X A B C (by bk)
  have h9 : NC D E F := «lemma:equalanglesNC» X V W D E F (by bk)
  have h10 : EA C B A X V U := «lemma:equalanglesflip» A B C U V X (by bk)
  have h12 : EA A B C X V U := «lemma:equalanglestransitive» A B C C B A X V U (by bk) h10
  have h13 : EA F E D W V X := «lemma:equalanglesflip» D E F X V W (by bk)
  have h15 : EA D E F W V X := «lemma:equalanglestransitive» D E F F E D W V X (by bk) h13
  have h17 : AS D E F A B C W V U := ⟨X, h15, h12, (show BE W X U by bk)⟩
  have h18 : NC U V X := «lemma:equalanglesNC» A B C U V X (by bk)
  have h19 : CO U X W := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE U X W by bk)))))
  have h29 : NC U V W := by
    have hf : (CO U V W) → False := by
      intro h23
      have h26 : CO U W U := Or.inr (Or.inl (show U = U by bk))
      have h27 : CO V X U := «lemma:collinear5» U W V X U (by bk) (by bk) (by bk) h26
      exact nc_co_false h18 (show CO U V X by bk)
    exact nc_of_not_co hf
  have h32 : AS D E F A B C U V W := «lemma:anglesumcongruence» D E F A B C W V U U V W h17 (by bk)
  exact h32

end Euclid
