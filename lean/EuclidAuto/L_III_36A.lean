import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_3_6b
import EuclidAuto.L_8_2
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_TWassociative
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_TWsubstitution
import EuclidAuto.L_TWunique
import EuclidAuto.L_collinearright
import EuclidAuto.L_oppositesideflip
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.L_squaresequal
import EuclidAuto.Prop10
import EuclidAuto.Prop46
import EuclidAuto.Prop47
import EuclidAuto.PropII_6
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.36A» (A C D F a b c d e f g h P Q R S : 𝕄) (h1 : BE A C D) (h2 : EE F A F C) (h3 : RE a b c d) (h4 : EE a b A D) (h5 : EE b c D C) (h6 : SQ e f g h) (h7 : EE e f F C) (h8 : SQ P Q R S) (h9 : EE P Q F D) :
    TW a b c d e f g h P Q R S := by
  obtain ⟨G, h11⟩ := «proposition:10» A C (by bk)
  have h14 : BE G C D := «lemma:3.6a» A G C D (by bk) h1
  have h15 : BE A G D := «lemma:3.6b» A G C D (by bk) h1
  have h155 : TW a b c d e f g h P Q R S := by
    have hf : (¬(TW a b c d e f g h P Q R S)) → False := by
      intro h17
      have h23 : ¬(F = G) := by
        intro h18
        have h19 : EE e f G C := by subst h18; exact h7
        have h20 : EE P Q G D := by subst h18; exact h9
        have h21 : TW a b c d e f g h P Q R S := «proposition:II.6» A G C D a b c d e f g h P Q R S (by bk) (by bk) h1 h3 h4 h5 h6 h19 h8 h20
        exact (show ¬(TW a b c d e f g h P Q R S) by bk) h21
      have h24 : NE F G := h23
      have h28 : RR A G F := ⟨C, (show BE A G C by bk), (show EE A G C G by bk), (show EE A F C F by bk), (show NE G F by bk)⟩
      have h29 : CO A G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show BE A G C by bk)))))
      have h32 : RR C G F := «lemma:collinearright» A G F C h28 h29 (by bk)
      have h33 : RR F G C := «lemma:8.2» C G F h32
      have h34 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
      have h37 : RR D G F := «lemma:collinearright» A G F D h28 h34 (by bk)
      have h38 : RR F G D := «lemma:8.2» D G F h37
      have h39 : NC F G C := «lemma:rightangleNC» F G C h33
      have h40 : NC F G D := «lemma:rightangleNC» F G D h38
      have h49 : TR G F C := (show NC G F C by bk)
      have h50 : TR G F D := (show NC G F D by bk)
      obtain ⟨i, j, h51⟩ := «proposition:46» G F C (by bk) (by bk)
      have h55 : OS j F G C := «lemma:oppositesideflip» j G F C (by bk)
      obtain ⟨k, l, h56⟩ := «proposition:46» G C F (by bk) (by bk)
      have h60 : OS l C G F := «lemma:oppositesideflip» l G C F (by bk)
      obtain ⟨m, n, h61⟩ := «proposition:46» F C G (by bk) (by bk)
      have h65 : OS n C F G := «lemma:oppositesideflip» n F C G (by bk)
      obtain ⟨o, p, h66⟩ := «proposition:47» G F C i j k l m n h49 h33 (by bk) h55 (by bk) h60 (by bk) h65
      have h73 : EF F o p n G F i j := «axiom:EFsymmetric» G F i j F o p n (by bk)
      have h74 : EF o C m p G C k l := «axiom:EFsymmetric» G C k l o C m p (by bk)
      have h75 : RE F C m n := «lemma:squarerectangle» F C m n (by bk)
      have h76 : (RR n F C) ∧ (RR F C m) ∧ (RR C m n) ∧ (RR m n F) ∧ (CR F m C n) := h75
      obtain ⟨B, h78⟩ := (show CR F m C n by bk)
      have h82 : NC F C m := «lemma:rightangleNC» F C m (by bk)
      have h83 : EF F C m n F C m n := «lemma:EFreflexive» F B m C n (by bk) (by bk) h82
      have h84 : TW G F i j G C k l F C m n := ⟨F, C, m, n, o, p, (show PG F C m n by bk), (show BE F o C by bk), (show BE n p m by bk), (show PG F o p n by bk), (show PG o C m p by bk), h73, h74, h83⟩
      obtain ⟨q, r, h85⟩ := «proposition:46» G F D (by bk) (by bk)
      have h89 : OS r F G D := «lemma:oppositesideflip» r G F D (by bk)
      obtain ⟨s, t, h90⟩ := «proposition:46» G D F (by bk) (by bk)
      have h94 : OS t D G F := «lemma:oppositesideflip» t G D F (by bk)
      obtain ⟨u, v, h95⟩ := «proposition:46» F D G (by bk) (by bk)
      have h99 : OS v D F G := «lemma:oppositesideflip» v F D G (by bk)
      obtain ⟨w, x, h100⟩ := «proposition:47» G F D q r s t u v h50 h38 (by bk) h89 (by bk) h94 (by bk) h99
      have h107 : EF F w x v G F q r := «axiom:EFsymmetric» G F q r F w x v (by bk)
      have h108 : EF w D u x G D s t := «axiom:EFsymmetric» G D s t w D u x (by bk)
      have h109 : RE F D u v := «lemma:squarerectangle» F D u v (by bk)
      have h110 : (RR v F D) ∧ (RR F D u) ∧ (RR D u v) ∧ (RR u v F) ∧ (CR F u D v) := h109
      obtain ⟨H, h112⟩ := (show CR F u D v by bk)
      have h116 : NC F D u := «lemma:rightangleNC» F D u (by bk)
      have h117 : EF F D u v F D u v := «lemma:EFreflexive» F H u D v (by bk) (by bk) h116
      have h118 : TW G F q r G D s t F D u v := ⟨F, D, u, v, w, x, (show PG F D u v by bk), (show BE F w D by bk), (show BE v x u by bk), (show PG F w x v by bk), (show PG w D u x by bk), h107, h108, h117⟩
      have h121 : TW a b c d G C k l G D s t := «proposition:II.6» A G C D a b c d G C k l G D s t (by bk) (by bk) h1 h3 h4 h5 (by bk) (by bk) (by bk) (by bk)
      have h122 : TW G C k l G F i j F C m n := «lemma:TWcommutative» G F i j G C k l F C m n h84
      have h123 : TW G D s t G F q r F D u v := «lemma:TWcommutative» G F q r G D s t F D u v h118
      have h125 : EF G F q r G F i j := «lemma:squaresequal» G F G F q r i j (by bk) (by bk) (by bk)
      have h126 : RE G D s t := «lemma:squarerectangle» G D s t (by bk)
      have h127 : (RR t G D) ∧ (RR G D s) ∧ (RR D s t) ∧ (RR s t G) ∧ (CR G s D t) := h126
      obtain ⟨I, h129⟩ := (show CR G s D t by bk)
      have h133 : NC G D s := «lemma:rightangleNC» G D s (by bk)
      have h134 : EF G D s t G D s t := «lemma:EFreflexive» G I s D t (by bk) (by bk) h133
      have h135 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h3
      obtain ⟨J, h137⟩ := (show CR a c b d by bk)
      have h141 : NC a b c := «lemma:rightangleNC» a b c (by bk)
      have h142 : EF a b c d a b c d := «lemma:EFreflexive» a J c b d (by bk) (by bk) h141
      have h143 : TW G D s t G F i j F D u v := «lemma:TWsubstitution» G D s t G F q r F D u v G D s t G F i j F D u v h123 h134 h125 h117
      obtain ⟨U, V, W, X, h144⟩ := «lemma:TWassociative» a b c d G C k l G D s t G F i j F D u v h121 h143
      have h147 : EF U V W X F C m n := «lemma:TWunique» G C k l G F i j U V W X F C m n (by bk) h122
      have h148 : TW a b c d F C m n F D u v := «lemma:TWsubstitution» a b c d U V W X F D u v a b c d F C m n F D u v (by bk) h142 h147 h117
      have h150 : EF F C m n e f g h := «lemma:squaresequal» F C e f m n g h (by bk) (by bk) h6
      have h152 : EF F D u v P Q R S := «lemma:squaresequal» F D P Q u v R S (by bk) (by bk) h8
      have h153 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» a b c d F C m n F D u v a b c d e f g h P Q R S h148 h142 h150 h152
      exact (show ¬(TW a b c d e f g h P Q R S) by bk) h153
    exact Classical.byContradiction hf
  exact h155

end Euclid
