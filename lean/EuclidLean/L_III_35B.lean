import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_TWcommutative
import EuclidLean.L_TWsubstitution
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesideflip
import EuclidLean.L_rectanglesequal
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.L_squaresequal
import EuclidLean.Prop46
import EuclidLean.Prop47

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.35B» (A E C F a b c d e f g h P Q R S : 𝕄) (h1 : BE A E C) (h2 : EE E A E C) (h3 : EE F A F C) (h4 : NE F E) (h5 : RE a b c d) (h6 : EE a b A E) (h7 : EE b c E C) (h8 : SQ e f g h) (h9 : EE e f F E) (h10 : SQ P Q R S) (h11 : EE P Q F C) :
    TW a b c d e f g h P Q R S := by
  have h12 : NE E F := «lemma:inequalitysymmetric» F E h4
  have h13 : EE A E C E := («lemma:congruenceflip» E A E C h2).1
  have h14 : EE A F C F := («lemma:congruenceflip» F A F C h3).1
  have h15 : RR A E F := ⟨C, h1, h13, h14, h12⟩
  have h16 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h17 : NE E C := («lemma:betweennotequal» A E C h1).1
  have h18 : NE C E := «lemma:inequalitysymmetric» E C h17
  have h19 : RR C E F := «lemma:collinearright» A E F C h15 h16 h18
  have h20 : RR F E C := «lemma:8.2» C E F h19
  have h21 : NC F E C := «lemma:rightangleNC» F E C h20
  have h22 : NC E F C := («lemma:NCorder» F E C h21).1
  have h23 : NC E C F := («lemma:NCorder» F E C h21).2.1
  have h24 : NC F C E := («lemma:NCorder» E F C h22).2.1
  have h25 : NE F C := («lemma:NCdistinct» F C E h24).1
  have h26 : TR E F C := h22
  obtain ⟨i, j, h27⟩ := «proposition:46» E F C h12 h22
  have h28 : SQ E F i j := h27.1
  have h29 : PG E F i j := h27.2.2
  have h30 : OS j E F C := h27.2.1
  have h31 : OS j F E C := «lemma:oppositesideflip» j E F C h30
  obtain ⟨k, l, h32⟩ := «proposition:46» E C F h17 h23
  have h33 : SQ E C k l := h32.1
  have h34 : PG E C k l := h32.2.2
  have h35 : OS l E C F := h32.2.1
  have h36 : OS l C E F := «lemma:oppositesideflip» l E C F h35
  obtain ⟨m, n, h37⟩ := «proposition:46» F C E h25 h24
  have h38 : SQ F C m n := h37.1
  have h39 : PG F C m n := h37.2.2
  have h40 : OS n F C E := h37.2.1
  have h41 : OS n C F E := «lemma:oppositesideflip» n F C E h40
  obtain ⟨o, p, h42⟩ := «proposition:47» E F C i j k l m n h26 h20 h28 h31 h33 h36 h38 h41
  have h43 : PG F o p n := h42.1
  have h44 : BE F o C := h42.2.1
  have h45 : PG o C m p := h42.2.2.1
  have h46 : BE n p m := h42.2.2.2.1
  have h47 : EF E F i j F o p n := h42.2.2.2.2.1
  have h48 : EF E C k l o C m p := h42.2.2.2.2.2
  have h49 : EF F o p n E F i j := «axiom:EFsymmetric» E F i j F o p n h47
  have h50 : EF o C m p E C k l := «axiom:EFsymmetric» E C k l o C m p h48
  have h51 : RE F C m n := «lemma:squarerectangle» F C m n h38
  have h52 : (RR n F C) ∧ (RR F C m) ∧ (RR C m n) ∧ (RR m n F) ∧ (CR F m C n) := h51
  have h53 : CR F m C n := h52.2.2.2.2
  obtain ⟨B, h54⟩ := id h53
  have h55 : BE F B m := h54.1
  have h56 : BE C B n := h54.2
  have h57 : RR F C m := h52.2.1
  have h58 : NC F C m := «lemma:rightangleNC» F C m h57
  have h59 : EF F C m n F C m n := «lemma:EFreflexive» F B m C n h55 h56 h58
  have h60 : TW E F i j E C k l F C m n := ⟨F, C, m, n, o, p, h39, h44, h46, h43, h45, h49, h50, h59⟩
  have h61 : TW E C k l E F i j F C m n := «lemma:TWcommutative» E F i j E C k l F C m n h60
  have h62 : RE E C k l := «lemma:squarerectangle» E C k l h33
  have h63 : EE A E E C := («lemma:congruenceflip» E A E C h2).2.1
  have h64 : EE a b E C := «lemma:congruencetransitive» a b A E E C h6 h63
  have h65 : EE E C a b := «lemma:congruencesymmetric» a b E C h64
  have h66 : (EE E C k l) ∧ (EE E C C k) ∧ (EE E C l E) ∧ (RR l E C) ∧ (RR E C k) ∧ (RR C k l) ∧ (RR k l E) := h33
  have h67 : EE E C C k := h66.2.1
  have h68 : EE C k E C := «lemma:congruencesymmetric» E C C k h67
  have h69 : EE E C b c := «lemma:congruencesymmetric» b c E C h7
  have h70 : EE C k b c := «lemma:congruencetransitive» C k E C b c h68 h69
  have h71 : EF E C k l a b c d := «lemma:rectanglesequal» E C k l a b c d h62 h5 h65 h70
  have h72 : EE F E e f := «lemma:congruencesymmetric» e f F E h9
  have h73 : EE E F e f := («lemma:congruenceflip» F E e f h72).2.1
  have h74 : EF E F i j e f g h := «lemma:squaresequal» E F e f i j g h h73 h28 h8
  have h75 : EE F C P Q := «lemma:congruencesymmetric» P Q F C h11
  have h76 : EF F C m n P Q R S := «lemma:squaresequal» F C P Q m n R S h75 h38 h10
  have h77 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» E C k l E F i j F C m n a b c d e f g h P Q R S h61 h71 h74 h76
  exact h77

end Euclid
