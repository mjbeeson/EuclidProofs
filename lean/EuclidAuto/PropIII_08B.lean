import EuclidAuto.Basic
import EuclidAuto.L_collinear4
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_lessthancongruence
import EuclidAuto.L_lessthancongruence2
import EuclidAuto.L_togethersplit
import EuclidAuto.L_ttcancel
import EuclidAuto.Prop20
import EuclidAuto.Prop21
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08B» (J M A D G K L Q : 𝕄) (h1 : CI J M M A) (h2 : OC D J) (h3 : BE D G M) (h4 : EE M A M G) (h5 : EE M A M K) (h6 : EE M A M L) (h7 : BE D K Q) (h8 : BE M Q L) (h9 : NC D Q L) :
    (LT D G D K) ∧ (LT D K D L) := by
  have h26 : NC M K D := by
    have hf : (CO M K D) → False := by
      intro h12
      have h13 : CO D K Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h16 : CO K Q M := «lemma:collinear4» D K Q M h13 (by bk) (by bk)
      have h17 : CO M Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h20 : CO Q K L := «lemma:collinear4» M Q K L (by bk) h17 (by bk)
      have h24 : CO Q D L := «lemma:collinear4» K Q D L (by bk) (by bk) (by bk)
      exact nc_co_false h9 (show CO D Q L by bk)
    exact nc_of_not_co hf
  have h30 : TR K M D := (show NC K M D by bk)
  have h31 : TG M K K D M D := «proposition:20» K M D h30
  have h33 : EE M K M G := «lemma:congruencetransitive» M K M A M G (by bk) h4
  have h36 : LT G D K D := «lemma:togethersplit» M K D G h31 h33 (by bk) (by bk)
  have h37 : EE G D D G := «cn:equalityreverse» G D
  have h38 : LT D G K D := «lemma:lessthancongruence2» G D K D D G h36 h37
  have h39 : EE K D D K := «cn:equalityreverse» K D
  have h40 : LT D G D K := «lemma:lessthancongruence» D G K D D K h38 h39
  have h55 : NC L D M := by
    have hf : (CO L D M) → False := by
      intro h44
      have h45 : CO M Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h50 : CO M D Q := «lemma:collinear4» L M D Q (by bk) (by bk) (by bk)
      have h53 : CO Q D L := «lemma:collinear4» M Q D L (by bk) h45 (by bk)
      exact nc_co_false h9 (show CO D Q L by bk)
    exact nc_of_not_co hf
  have h58 : TR L D M := h55
  have h60 : TT D L L M D K K M := («proposition:21» L D M Q K h58 (by bk) h7).1
  have h64 : EE M L M K := «lemma:congruencetransitive» M L M A M K (by bk) h5
  have h68 : LT D K D L := «lemma:ttcancel» D L L M D K K M h60 (by bk)
  exact (show (LT D G D K) ∧ (LT D K D L) by bk)

end Euclid
