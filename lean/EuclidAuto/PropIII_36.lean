import EuclidAuto.Basic
import EuclidAuto.L_8_2
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_III_18
import EuclidAuto.L_III_36A
import EuclidAuto.L_TWcancel
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_collinearright
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_oppositesideflip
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

theorem «proposition:III.36» (J F P Q A C D B a b c d e f g h : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON C J) (h4 : BE A C D) (h5 : TA D B J B) (h6 : RE a b c d) (h7 : EE a b A D) (h8 : EE b c D C) (h9 : SQ e f g h) (h10 : EE e f D B) :
    EF a b c d e f g h := by
  have h11 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h12 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h3
  have h14 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h11 (by bk)
  obtain ⟨K, L, M, N, h15⟩ := id h5
  have h18 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 (by bk)
  have h19 : EE F B F C := «lemma:congruencetransitive» F B P Q F C h18 (by bk)
  have h20 : PA F B D B B := «lemma:III.18» J F P Q D B B h1 h5
  obtain ⟨R, h21⟩ := id h20
  have h26 : NC R B F := «lemma:rightangleNC» R B F (by bk)
  have h28 : RR D B F := «lemma:collinearright» R B F D (by bk) (by bk) (by bk)
  have h29 : RR F B D := «lemma:8.2» D B F h28
  have h30 : NC F B D := «lemma:rightangleNC» F B D h29
  have h37 : TR B F D := (show NC B F D by bk)
  obtain ⟨i, j, h38⟩ := «proposition:46» B F D (by bk) (by bk)
  have h42 : OS j F B D := «lemma:oppositesideflip» j B F D (by bk)
  obtain ⟨k, l, h43⟩ := «proposition:46» B D F (by bk) (by bk)
  have h47 : OS l D B F := «lemma:oppositesideflip» l B D F (by bk)
  obtain ⟨m, n, h48⟩ := «proposition:46» F D B (by bk) (by bk)
  have h52 : OS n D F B := «lemma:oppositesideflip» n F D B (by bk)
  obtain ⟨o, p, h53⟩ := «proposition:47» B F D i j k l m n h37 h29 (by bk) h42 (by bk) h47 (by bk) h52
  have h60 : EF F o p n B F i j := «axiom:EFsymmetric» B F i j F o p n (by bk)
  have h61 : EF o D m p B D k l := «axiom:EFsymmetric» B D k l o D m p (by bk)
  have h62 : RE F D m n := «lemma:squarerectangle» F D m n (by bk)
  have h63 : (RR n F D) ∧ (RR F D m) ∧ (RR D m n) ∧ (RR m n F) ∧ (CR F m D n) := h62
  obtain ⟨G, h65⟩ := (show CR F m D n by bk)
  have h69 : NC F D m := «lemma:rightangleNC» F D m (by bk)
  have h70 : EF F D m n F D m n := «lemma:EFreflexive» F G m D n (by bk) (by bk) h69
  have h71 : TW B F i j B D k l F D m n := ⟨F, D, m, n, o, p, (show PG F D m n by bk), (show BE F o D by bk), (show BE n p m by bk), (show PG F o p n by bk), (show PG o D m p by bk), h60, h61, h70⟩
  have h74 : TW a b c d B F i j F D m n := «lemma:III.36A» A C D F a b c d B F i j F D m n h4 h14 h6 h7 h8 (by bk) (by bk) (by bk) (by bk)
  have h75 : TW B F i j a b c d F D m n := «lemma:TWcommutative» a b c d B F i j F D m n h74
  have h76 : RE B F i j := «lemma:squarerectangle» B F i j (by bk)
  have h77 : (RR j B F) ∧ (RR B F i) ∧ (RR F i j) ∧ (RR i j B) ∧ (CR B i F j) := h76
  obtain ⟨H, h79⟩ := (show CR B i F j by bk)
  have h83 : NC B F i := «lemma:rightangleNC» B F i (by bk)
  have h84 : EF B F i j B F i j := «lemma:EFreflexive» B H i F j (by bk) (by bk) h83
  have h85 : EF a b c d B D k l := «lemma:TWcancel» B F i j a b c d F D m n B F i j B D k l F D m n h75 h71 h84 h70
  have h88 : EF B D k l e f g h := «lemma:squaresequal» B D e f k l g h (by bk) (by bk) h9
  have h89 : EF a b c d e f g h := «axiom:EFtransitive» a b c d B D k l e f g h h85 h88
  exact h89

end Euclid
