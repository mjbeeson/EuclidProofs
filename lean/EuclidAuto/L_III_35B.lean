import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_TWsubstitution
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_rectanglesequal
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.L_squaresequal
import EuclidAuto.Prop46
import EuclidAuto.Prop47
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.35B» (A E C F a b c d e f g h P Q R S : 𝕄) (h1 : BE A E C) (h2 : EE E A E C) (h3 : EE F A F C) (h4 : NE F E) (h5 : RE a b c d) (h6 : EE a b A E) (h7 : EE b c E C) (h8 : SQ e f g h) (h9 : EE e f F E) (h10 : SQ P Q R S) (h11 : EE P Q F C) :
    TW a b c d e f g h P Q R S := by
  have h15 : RR A E F := ⟨C, h1, (show EE A E C E by bk), (show EE A F C F by bk), (show NE E F by bk)⟩
  have h16 : CO A E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  have h19 : RR C E F := «lemma:collinearright» A E F C h15 h16 (by bk)
  have h20 : RR F E C := «lemma:8.2» C E F h19
  have h21 : NC F E C := «lemma:rightangleNC» F E C h20
  have h26 : TR E F C := (show NC E F C by bk)
  obtain ⟨i, j, h27⟩ := «proposition:46» E F C (by bk) (by bk)
  have h31 : OS j F E C := «lemma:oppositesideflip» j E F C (by bk)
  obtain ⟨k, l, h32⟩ := «proposition:46» E C F (by bk) (by bk)
  have h36 : OS l C E F := «lemma:oppositesideflip» l E C F (by bk)
  obtain ⟨m, n, h37⟩ := «proposition:46» F C E (by bk) (by bk)
  have h41 : OS n C F E := «lemma:oppositesideflip» n F C E (by bk)
  obtain ⟨o, p, h42⟩ := «proposition:47» E F C i j k l m n h26 h20 (by bk) h31 (by bk) h36 (by bk) h41
  have h49 : EF F o p n E F i j := «axiom:EFsymmetric» E F i j F o p n (by bk)
  have h50 : EF o C m p E C k l := «axiom:EFsymmetric» E C k l o C m p (by bk)
  have h51 : RE F C m n := «lemma:squarerectangle» F C m n (by bk)
  have h52 : (RR n F C) ∧ (RR F C m) ∧ (RR C m n) ∧ (RR m n F) ∧ (CR F m C n) := h51
  obtain ⟨B, h54⟩ := (show CR F m C n by bk)
  have h58 : NC F C m := «lemma:rightangleNC» F C m (by bk)
  have h59 : EF F C m n F C m n := «lemma:EFreflexive» F B m C n (by bk) (by bk) h58
  have h60 : TW E F i j E C k l F C m n := ⟨F, C, m, n, o, p, (show PG F C m n by bk), (show BE F o C by bk), (show BE n p m by bk), (show PG F o p n by bk), (show PG o C m p by bk), h49, h50, h59⟩
  have h61 : TW E C k l E F i j F C m n := «lemma:TWcommutative» E F i j E C k l F C m n h60
  have h62 : RE E C k l := «lemma:squarerectangle» E C k l (by bk)
  have h64 : EE a b E C := «lemma:congruencetransitive» a b A E E C h6 (by bk)
  have h66 : (EE E C k l) ∧ (EE E C C k) ∧ (EE E C l E) ∧ (RR l E C) ∧ (RR E C k) ∧ (RR C k l) ∧ (RR k l E) := (show SQ E C k l by bk)
  have h70 : EE C k b c := «lemma:congruencetransitive» C k E C b c (by bk) (by bk)
  have h71 : EF E C k l a b c d := «lemma:rectanglesequal» E C k l a b c d h62 h5 (by bk) h70
  have h74 : EF E F i j e f g h := «lemma:squaresequal» E F e f i j g h (by bk) (by bk) h8
  have h76 : EF F C m n P Q R S := «lemma:squaresequal» F C P Q m n R S (by bk) (by bk) h10
  have h77 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» E C k l E F i j F C m n a b c d e f g h P Q R S h61 h71 h74 h76
  exact h77

end Euclid
