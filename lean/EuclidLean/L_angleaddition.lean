import EuclidLean.Basic
import EuclidLean.L_9_5
import EuclidLean.L_NCdistinct
import EuclidLean.L_NChelper
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_equalanglesNC
import EuclidLean.L_equalanglesflip
import EuclidLean.L_equalangleshelper
import EuclidLean.L_equalanglessymmetric
import EuclidLean.L_equalanglestransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_layoff
import EuclidLean.L_oppositesidesymmetric
import EuclidLean.L_ray2
import EuclidLean.L_ray4
import EuclidLean.L_ray5
import EuclidLean.L_rayimpliescollinear
import EuclidLean.L_raystrict
import EuclidLean.Prop04
import EuclidLean.Prop14

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:angleaddition» (A B C D E F P Q R a b c d e f p q r : 𝕄) (h1 : AS A B C D E F P Q R) (h2 : EA A B C a b c) (h3 : EA D E F d e f) (h4 : AS a b c d e f p q r) :
    EA P Q R p q r := by
  obtain ⟨S, h5⟩ := id h1
  obtain ⟨s, h6⟩ := id h4
  have h7 : EA A B C P Q S := h5.1
  have h8 : EA D E F S Q R := h5.2.1
  have h9 : BE P S R := h5.2.2
  have h10 : EA a b c p q s := h6.1
  have h11 : EA d e f s q r := h6.2.1
  have h12 : NC P Q S := «lemma:equalanglesNC» A B C P Q S h7
  have h13 : NC S Q R := «lemma:equalanglesNC» D E F S Q R h8
  have h14 : NE Q P := («lemma:NCdistinct» P Q S h12).2.2.2.1
  have h15 : NE Q S := («lemma:NCdistinct» P Q S h12).2.1
  have h16 : NE Q R := («lemma:NCdistinct» S Q R h13).2.1
  have h17 : NC p q s := «lemma:equalanglesNC» a b c p q s h10
  have h18 : NC s q r := «lemma:equalanglesNC» d e f s q r h11
  have h19 : NE q p := («lemma:NCdistinct» p q s h17).2.2.2.1
  have h20 : NE q r := («lemma:NCdistinct» s q r h18).2.1
  have h21 : NE q s := («lemma:NCdistinct» p q s h17).2.1
  obtain ⟨G, h22⟩ := «lemma:layoff» q p Q P h19 h14
  have h23 : RA q p G := h22.1
  obtain ⟨H, h24⟩ := «lemma:layoff» q s Q S h21 h15
  have h25 : RA q s H := h24.1
  obtain ⟨K, h26⟩ := «lemma:layoff» q r Q R h20 h16
  have h27 : RA q r K := h26.1
  have h28 : EE q K Q R := h26.2
  have h29 : EA P Q S A B C := «lemma:equalanglessymmetric» A B C P Q S h7
  have h30 : EA P Q S a b c := «lemma:equalanglestransitive» P Q S A B C a b c h29 h2
  have h31 : EA P Q S p q s := «lemma:equalanglestransitive» P Q S a b c p q s h30 h10
  have h32 : EA P Q S G q H := «lemma:equalangleshelper» P Q S p q s G H h31 h23 h25
  have h33 : EA S Q R D E F := «lemma:equalanglessymmetric» D E F S Q R h8
  have h34 : EA S Q R d e f := «lemma:equalanglestransitive» S Q R D E F d e f h33 h3
  have h35 : EA S Q R s q r := «lemma:equalanglestransitive» S Q R d e f s q r h34 h11
  have h36 : EA S Q R H q K := «lemma:equalangleshelper» S Q R s q r H K h35 h25 h27
  have h37 : NC G q H := «lemma:equalanglesNC» P Q S G q H h32
  have h38 : EE q G Q P := h22.2
  have h39 : EE q H Q S := h24.2
  have h40 : EA G q H P Q S := «lemma:equalanglessymmetric» P Q S G q H h32
  have h41 : (EE G H P S) ∧ (EA q G H Q P S) ∧ (EA q H G Q S P) := «proposition:04» q G Q P H S h38 h39 h40
  have h42 : EE G H P S := h41.1
  have h43 : EA q H G Q S P := h41.2.2
  have h44 : EA H q K S Q R := «lemma:equalanglessymmetric» S Q R H q K h36
  have h45 : (EE H K S R) ∧ (EA q H K Q S R) ∧ (EA q K H Q R S) := «proposition:04» q H Q S K R h39 h28 h44
  have h46 : EE H K S R := h45.1
  have h47 : EA q H K Q S R := h45.2.1
  have h48 : EA G H q P S Q := «lemma:equalanglesflip» q H G Q S P h43
  have h49 : Q = Q := «cn:equalityreflexive» Q
  have h50 : NE S Q := («lemma:NCdistinct» S Q R h13).1
  have h51 : RA S Q Q := «lemma:ray4» S Q Q (Or.inr (Or.inl h49)) h50
  have h52 : SU P S Q Q R := ⟨h51, h9⟩
  have h53 : RT G H q q H K := ⟨P, S, R, Q, Q, h52, h48, h47⟩
  have h54 : BE p s r := h6.2.2
  have h55 : CO q s H := «lemma:rayimpliescollinear» q s H h25
  have h56 : CO q H s := («lemma:collinearorder» q s H h55).2.2.2.1
  have h57 : NC G q H := h37
  have h58 : CO q p G := «lemma:rayimpliescollinear» q p G h23
  have h59 : CO G q p := («lemma:collinearorder» q p G h58).2.2.1
  have h60 : q = q := «cn:equalityreflexive» q
  have h61 : CO G q q := Or.inr (Or.inr (Or.inl h60))
  have h62 : NE q p := «lemma:ray2» q p G h23
  have h63 : NE p q := «lemma:inequalitysymmetric» q p h62
  have h64 : NC p q H := «lemma:NChelper» G q H p q h57 h59 h61 h63
  have h65 : NC q H p := («lemma:NCorder» p q H h64).2.1
  have h66 : OS p q H r := ⟨s, h54, h56, h65⟩
  have h67 : OS r q H p := «lemma:oppositesidesymmetric» p q H r h66
  have h68 : CO q H q := Or.inr (Or.inl h60)
  have h69 : RA q K r := «lemma:ray5» q r K h27
  have h70 : OS K q H p := «lemma:9.5» r q H p q K h67 h69 h68
  have h71 : OS p q H K := «lemma:oppositesidesymmetric» K q H p h70
  have h72 : RA q G p := «lemma:ray5» q p G h23
  have h73 : OS G q H K := «lemma:9.5» p q H K q G h71 h72 h68
  have h74 : OS K q H G := «lemma:oppositesidesymmetric» G q H K h73
  have h75 : NE q H := «lemma:raystrict» q s H h25
  have h76 : NE H q := «lemma:inequalitysymmetric» q H h75
  have h77 : RA H q q := «lemma:ray4» H q q (Or.inr (Or.inl h60)) h76
  have h78 : BE G H K := («proposition:14» G H q q K h53 h77 h74).2
  have h79 : EE G K P R := «cn:sumofparts» G H P S K R h42 h46 h78 h9
  have h80 : EE q G Q P := h22.2
  have h81 : EE q K Q R := h26.2
  have h82 : P = P := «cn:equalityreflexive» P
  have h83 : R = R := «cn:equalityreflexive» R
  have h84 : RA Q P P := «lemma:ray4» Q P P (Or.inr (Or.inl h82)) h14
  have h85 : RA Q R R := «lemma:ray4» Q R R (Or.inr (Or.inl h83)) h16
  have h86 : NC P S Q := («lemma:NCorder» P Q S h12).2.2.2.1
  have h87 : CO P S R := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  have h88 : P = P := «cn:equalityreflexive» P
  have h89 : CO P S P := Or.inr (Or.inl h88)
  have h90 : NE P R := («lemma:betweennotequal» P S R h9).2.2
  have h91 : NC P R Q := «lemma:NChelper» P S Q P R h86 h89 h87 h90
  have h92 : NC P Q R := («lemma:NCorder» P R Q h91).2.2.2.1
  have h93 : EE Q P q G := «lemma:congruencesymmetric» q G Q P h80
  have h94 : EE Q R q K := «lemma:congruencesymmetric» q K Q R h81
  have h95 : EE P R G K := «lemma:congruencesymmetric» G K P R h79
  have h96 : EA P Q R p q r := ⟨P, R, G, K, h84, h85, h23, h27, h93, h94, h95, h92⟩
  exact h96

end Euclid
