import EuclidAuto.Basic
import EuclidAuto.L_9_5
import EuclidAuto.L_NChelper
import EuclidAuto.L_equalanglesNC
import EuclidAuto.L_equalanglesflip
import EuclidAuto.L_equalangleshelper
import EuclidAuto.L_equalanglestransitive
import EuclidAuto.L_layoff
import EuclidAuto.L_oppositesidesymmetric
import EuclidAuto.L_ray2
import EuclidAuto.L_ray4
import EuclidAuto.L_ray5
import EuclidAuto.L_rayimpliescollinear
import EuclidAuto.L_raystrict
import EuclidAuto.Prop04
import EuclidAuto.Prop14
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleaddition» (A B C D E F P Q R a b c d e f p q r : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA A B C a b c) (h3 : EA D E F d e f) (h4 : AS a b c d e f p q r) :
    EA P Q R p q r := by
  obtain ⟨S, h5⟩ := id h1
  obtain ⟨s, h6⟩ := id h4
  have h12 : NC P Q S := «lemma:equalanglesNC» A B C P Q S (by bk)
  have h13 : NC S Q R := «lemma:equalanglesNC» D E F S Q R (by bk)
  have h17 : NC p q s := «lemma:equalanglesNC» a b c p q s (by bk)
  have h18 : NC s q r := «lemma:equalanglesNC» d e f s q r (by bk)
  obtain ⟨G, h22⟩ := «lemma:layoff» q p Q P (by bk) (by bk)
  obtain ⟨H, h24⟩ := «lemma:layoff» q s Q S (by bk) (by bk)
  obtain ⟨K, h26⟩ := «lemma:layoff» q r Q R (by bk) (by bk)
  have h30 : EA P Q S a b c := «lemma:equalanglestransitive» P Q S A B C a b c (by bk) h2
  have h31 : EA P Q S p q s := «lemma:equalanglestransitive» P Q S a b c p q s h30 (by bk)
  have h32 : EA P Q S G q H := «lemma:equalangleshelper» P Q S p q s G H h31 (by bk) (by bk)
  have h34 : EA S Q R d e f := «lemma:equalanglestransitive» S Q R D E F d e f (by bk) h3
  have h35 : EA S Q R s q r := «lemma:equalanglestransitive» S Q R d e f s q r h34 (by bk)
  have h36 : EA S Q R H q K := «lemma:equalangleshelper» S Q R s q r H K h35 (by bk) (by bk)
  have h37 : NC G q H := «lemma:equalanglesNC» P Q S G q H h32
  have h41 : (EE G H P S) ∧ (EA q G H Q P S) ∧ (EA q H G Q S P) := «proposition:04» q G Q P H S (by bk) (by bk) (by bk)
  have h45 : (EE H K S R) ∧ (EA q H K Q S R) ∧ (EA q K H Q R S) := «proposition:04» q H Q S K R (by bk) (by bk) (by bk)
  have h48 : EA G H q P S Q := «lemma:equalanglesflip» q H G Q S P (by bk)
  have h51 : RA S Q Q := «lemma:ray4» S Q Q (Or.inr (Or.inl (show Q = Q by bk))) (by bk)
  have h52 : SU P S Q Q R := ⟨h51, (show BE P S R by bk)⟩
  have h53 : RT G H q q H K := ⟨P, S, R, Q, Q, h52, h48, (show EA q H K Q S R by bk)⟩
  have h55 : CO q s H := «lemma:rayimpliescollinear» q s H (by bk)
  have h58 : CO q p G := «lemma:rayimpliescollinear» q p G (by bk)
  have h61 : CO G q q := Or.inr (Or.inr (Or.inl (show q = q by bk)))
  have h62 : NE q p := «lemma:ray2» q p G (by bk)
  have h64 : NC p q H := «lemma:NChelper» G q H p q (by bk) (by bk) h61 (by bk)
  have h66 : OS p q H r := ⟨s, (show BE p s r by bk), (show CO q H s by bk), (show NC q H p by bk)⟩
  have h67 : OS r q H p := «lemma:oppositesidesymmetric» p q H r h66
  have h68 : CO q H q := Or.inr (Or.inl (show q = q by bk))
  have h69 : RA q K r := «lemma:ray5» q r K (by bk)
  have h70 : OS K q H p := «lemma:9.5» r q H p q K h67 h69 h68
  have h71 : OS p q H K := «lemma:oppositesidesymmetric» K q H p h70
  have h72 : RA q G p := «lemma:ray5» q p G (by bk)
  have h73 : OS G q H K := «lemma:9.5» p q H K q G h71 h72 h68
  have h74 : OS K q H G := «lemma:oppositesidesymmetric» G q H K h73
  have h75 : NE q H := «lemma:raystrict» q s H (by bk)
  have h77 : RA H q q := «lemma:ray4» H q q (Or.inr (Or.inl (show q = q by bk))) (by bk)
  have h78 : BE G H K := («proposition:14» G H q q K h53 h77 h74).2
  have h79 : EE G K P R := «cn:sumofparts» G H P S K R (by bk) (by bk) h78 (by bk)
  have h84 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl (show P = P by bk))) (by bk)
  have h85 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl (show R = R by bk))) (by bk)
  have h87 : CO P S R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE P S R by bk)))))
  have h89 : CO P S P := Or.inr (Or.inl (show P = P by bk))
  have h91 : NC P R Q := «lemma:NChelper» P S Q P R (by bk) h89 h87 (by bk)
  have h96 : EA P Q R p q r := ⟨P, R, G, K, h84, h85, (show RA q p G by bk), (show RA q r K by bk), (show EE Q P q G by bk), (show EE Q R q K by bk), (show EE P R G K by bk), (show NC P Q R by bk)⟩
  exact h96

end Euclid
