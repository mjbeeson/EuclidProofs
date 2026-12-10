import EuclidLean.Basic
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinear4
import EuclidLean.L_collinearorder
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_lessthancongruence
import EuclidLean.L_lessthancongruence2
import EuclidLean.L_togethersplit
import EuclidLean.L_ttcancel
import EuclidLean.Prop20
import EuclidLean.Prop21

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.08B» (J M A D G K L Q : 𝕄) (h1 : CI J M M A) (h2 : OC D J) (h3 : BE D G M) (h4 : EE M A M G) (h5 : EE M A M K) (h6 : EE M A M L) (h7 : BE D K Q) (h8 : BE M Q L) (h9 : NC D Q L) :
    (LT D G D K) ∧ (LT D K D L) := by
  have h26 : NC M K D := by
    have hf : (CO M K D) → False := by
      intro h12
      have h13 : CO D K Q := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
      have h14 : CO D K M := («lemma:collinearorder» M K D h12).2.2.2.2
      have h15 : NE D K := («lemma:betweennotequal» D K Q h7).2.1
      have h16 : CO K Q M := «lemma:collinear4» D K Q M h13 h14 h15
      have h17 : CO M Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h18 : NE M Q := («lemma:betweennotequal» M Q L h8).2.1
      have h19 : CO M Q K := («lemma:collinearorder» K Q M h16).2.2.2.2
      have h20 : CO Q K L := «lemma:collinear4» M Q K L h19 h17 h18
      have h21 : CO K Q D := («lemma:collinearorder» D K Q h13).2.1
      have h22 : CO K Q L := («lemma:collinearorder» Q K L h20).1
      have h23 : NE K Q := («lemma:betweennotequal» D K Q h7).1
      have h24 : CO Q D L := «lemma:collinear4» K Q D L h21 h22 h23
      have h25 : CO D Q L := («lemma:collinearorder» Q D L h24).1
      exact nc_co_false h9 h25
    exact nc_of_not_co hf
  have h29 : NC K M D := («lemma:NCorder» M K D h26).1
  have h30 : TR K M D := h29
  have h31 : TG M K K D M D := «proposition:20» K M D h30
  have h32 : EE M K M A := «lemma:congruencesymmetric» M A M K h5
  have h33 : EE M K M G := «lemma:congruencetransitive» M K M A M G h32 h4
  have h34 : BE M G D := «axiom:betweennesssymmetry» D G M h3
  have h35 : NE M K := («lemma:NCdistinct» M K D h26).1
  have h36 : LT G D K D := «lemma:togethersplit» M K D G h31 h33 h34 h35
  have h37 : EE G D D G := «cn:equalityreverse» G D
  have h38 : LT D G K D := «lemma:lessthancongruence2» G D K D D G h36 h37
  have h39 : EE K D D K := «cn:equalityreverse» K D
  have h40 : LT D G D K := «lemma:lessthancongruence» D G K D D K h38 h39
  have h55 : NC L D M := by
    have hf : (CO L D M) → False := by
      intro h44
      have h45 : CO M Q L := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))
      have h46 : CO L M D := («lemma:collinearorder» L D M h44).2.2.2.1
      have h47 : CO L M Q := («lemma:collinearorder» M Q L h45).2.2.1
      have h48 : NE M L := («lemma:betweennotequal» M Q L h8).2.2
      have h49 : NE L M := «lemma:inequalitysymmetric» M L h48
      have h50 : CO M D Q := «lemma:collinear4» L M D Q h46 h47 h49
      have h51 : NE M Q := («lemma:betweennotequal» M Q L h8).2.1
      have h52 : CO M Q D := («lemma:collinearorder» M D Q h50).2.2.2.1
      have h53 : CO Q D L := «lemma:collinear4» M Q D L h52 h45 h51
      have h54 : CO D Q L := («lemma:collinearorder» Q D L h53).1
      exact nc_co_false h9 h54
    exact nc_of_not_co hf
  have h58 : TR L D M := h55
  have h59 : BE L Q M := «axiom:betweennesssymmetry» M Q L h8
  have h60 : TT D L L M D K K M := («proposition:21» L D M Q K h58 h59 h7).1
  have h63 : EE M L M A := «lemma:congruencesymmetric» M A M L h6
  have h64 : EE M L M K := «lemma:congruencetransitive» M L M A M K h63 h5
  have h65 : EE L M K M := («lemma:congruenceflip» M L M K h64).1
  have h68 : LT D K D L := «lemma:ttcancel» D L L M D K K M h60 h65
  have h70 : (LT D G D K) ∧ (LT D K D L) := ⟨h40, h68⟩
  exact h70

end Euclid
