import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_EFreflexive
import EuclidLean.L_III_18
import EuclidLean.L_III_36A
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_TWcancel
import EuclidLean.L_TWcommutative
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_oppositesideflip
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.L_squaresequal
import EuclidLean.Prop46
import EuclidLean.Prop47

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.36» (J F P Q A C D B a b c d e f g h : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON C J) (h4 : BE A C D) (h5 : TA D B J B) (h6 : RE a b c d) (h7 : EE a b A D) (h8 : EE b c D C) (h9 : SQ e f g h) (h10 : EE e f D B) :
    EF a b c d e f g h := by
  have h11 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h12 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h3
  have h13 : EE P Q F C := «lemma:congruencesymmetric» F C P Q h12
  have h14 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h11 h13
  obtain ⟨K, L, M, N, h15⟩ := id h5
  have h16 : ON B J := h15.2.1
  have h17 : NE D B := h15.2.2.2.2.2
  have h18 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h16
  have h19 : EE F B F C := «lemma:congruencetransitive» F B P Q F C h18 h13
  have h20 : PA F B D B B := «lemma:III.18» J F P Q D B B h1 h5
  obtain ⟨R, h21⟩ := id h20
  have h22 : CO D B R := h21.2.2.1
  have h23 : RR R B F := h21.2.2.2
  have h24 : CO B D R := («lemma:collinearorder» D B R h22).1
  have h25 : CO R B D := («lemma:collinearorder» B D R h24).2.2.1
  have h26 : NC R B F := «lemma:rightangleNC» R B F h23
  have h27 : NE R B := («lemma:NCdistinct» R B F h26).1
  have h28 : RR D B F := «lemma:collinearright» R B F D h23 h25 h17
  have h29 : RR F B D := «lemma:8.2» D B F h28
  have h30 : NC F B D := «lemma:rightangleNC» F B D h29
  have h31 : NC B F D := («lemma:NCorder» F B D h30).1
  have h32 : NC B D F := («lemma:NCorder» F B D h30).2.1
  have h33 : NC F D B := («lemma:NCorder» B F D h31).2.1
  have h34 : NE F D := («lemma:NCdistinct» F D B h33).1
  have h35 : NE B D := («lemma:NCdistinct» B D F h32).1
  have h36 : NE B F := («lemma:NCdistinct» B F D h31).1
  have h37 : TR B F D := h31
  obtain ⟨i, j, h38⟩ := «proposition:46» B F D h36 h31
  have h39 : SQ B F i j := h38.1
  have h40 : PG B F i j := h38.2.2
  have h41 : OS j B F D := h38.2.1
  have h42 : OS j F B D := «lemma:oppositesideflip» j B F D h41
  obtain ⟨k, l, h43⟩ := «proposition:46» B D F h35 h32
  have h44 : SQ B D k l := h43.1
  have h45 : PG B D k l := h43.2.2
  have h46 : OS l B D F := h43.2.1
  have h47 : OS l D B F := «lemma:oppositesideflip» l B D F h46
  obtain ⟨m, n, h48⟩ := «proposition:46» F D B h34 h33
  have h49 : SQ F D m n := h48.1
  have h50 : PG F D m n := h48.2.2
  have h51 : OS n F D B := h48.2.1
  have h52 : OS n D F B := «lemma:oppositesideflip» n F D B h51
  obtain ⟨o, p, h53⟩ := «proposition:47» B F D i j k l m n h37 h29 h39 h42 h44 h47 h49 h52
  have h54 : PG F o p n := h53.1
  have h55 : BE F o D := h53.2.1
  have h56 : PG o D m p := h53.2.2.1
  have h57 : BE n p m := h53.2.2.2.1
  have h58 : EF B F i j F o p n := h53.2.2.2.2.1
  have h59 : EF B D k l o D m p := h53.2.2.2.2.2
  have h60 : EF F o p n B F i j := «axiom:EFsymmetric» B F i j F o p n h58
  have h61 : EF o D m p B D k l := «axiom:EFsymmetric» B D k l o D m p h59
  have h62 : RE F D m n := «lemma:squarerectangle» F D m n h49
  have h63 : (RR n F D) ∧ (RR F D m) ∧ (RR D m n) ∧ (RR m n F) ∧ (CR F m D n) := h62
  have h64 : CR F m D n := h63.2.2.2.2
  obtain ⟨G, h65⟩ := id h64
  have h66 : BE F G m := h65.1
  have h67 : BE D G n := h65.2
  have h68 : RR F D m := h63.2.1
  have h69 : NC F D m := «lemma:rightangleNC» F D m h68
  have h70 : EF F D m n F D m n := «lemma:EFreflexive» F G m D n h66 h67 h69
  have h71 : TW B F i j B D k l F D m n := ⟨F, D, m, n, o, p, h50, h55, h57, h54, h56, h60, h61, h70⟩
  have h72 : EE B F F C := («lemma:congruenceflip» F B F C h19).2.1
  have h73 : EE F D F D := «cn:congruencereflexive» F D
  have h74 : TW a b c d B F i j F D m n := «lemma:III.36A» A C D F a b c d B F i j F D m n h4 h14 h6 h7 h8 h39 h72 h49 h73
  have h75 : TW B F i j a b c d F D m n := «lemma:TWcommutative» a b c d B F i j F D m n h74
  have h76 : RE B F i j := «lemma:squarerectangle» B F i j h39
  have h77 : (RR j B F) ∧ (RR B F i) ∧ (RR F i j) ∧ (RR i j B) ∧ (CR B i F j) := h76
  have h78 : CR B i F j := h77.2.2.2.2
  obtain ⟨H, h79⟩ := id h78
  have h80 : BE B H i := h79.1
  have h81 : BE F H j := h79.2
  have h82 : RR B F i := h77.2.1
  have h83 : NC B F i := «lemma:rightangleNC» B F i h82
  have h84 : EF B F i j B F i j := «lemma:EFreflexive» B H i F j h80 h81 h83
  have h85 : EF a b c d B D k l := «lemma:TWcancel» B F i j a b c d F D m n B F i j B D k l F D m n h75 h71 h84 h70
  have h86 : EE D B e f := «lemma:congruencesymmetric» e f D B h10
  have h87 : EE B D e f := («lemma:congruenceflip» D B e f h86).2.1
  have h88 : EF B D k l e f g h := «lemma:squaresequal» B D e f k l g h h87 h44 h9
  have h89 : EF a b c d e f g h := «axiom:EFtransitive» a b c d B D k l e f g h h85 h88
  exact h89

end Euclid
