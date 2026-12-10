import EuclidAuto.Basic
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
import EuclidAuto.Prop46
import EuclidAuto.Prop47
import EuclidAuto.PropII_5
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.35A» (A G C E F a b c d e f g h P Q R S : 𝕄) (h1 : BE A G C) (h2 : EE G A G C) (h3 : BE G E C) (h4 : EE F A F C) (h5 : NE F E) (h6 : RE a b c d) (h7 : EE a b A E) (h8 : EE b c E C) (h9 : SQ e f g h) (h10 : EE e f F E) (h11 : SQ P Q R S) (h12 : EE P Q F C) :
    TW a b c d e f g h P Q R S := by
  have h153 : TW a b c d e f g h P Q R S := by
    have hf : (¬(TW a b c d e f g h P Q R S)) → False := by
      intro h13
      have h20 : ¬(F = G) := by
        intro h14
        have h16 : EE e f G E := by subst h14; exact h10
        have h17 : EE P Q G C := by subst h14; exact h12
        have h18 : TW a b c d e f g h P Q R S := «proposition:II.5» A G C E a b c d e f g h P Q R S h1 (by bk) h3 h6 h7 h8 h9 h16 h11 h17
        exact (show ¬(TW a b c d e f g h P Q R S) by bk) h18
      have h21 : NE F G := h20
      have h25 : RR A G F := ⟨C, h1, (show EE A G C G by bk), (show EE A F C F by bk), (show NE G F by bk)⟩
      have h26 : CO A G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h29 : RR C G F := «lemma:collinearright» A G F C h25 h26 (by bk)
      have h30 : RR F G C := «lemma:8.2» C G F h29
      have h31 : CO G E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h35 : RR E G F := «lemma:collinearright» C G F E h29 (by bk) (by bk)
      have h36 : RR F G E := «lemma:8.2» E G F h35
      have h37 : NC F G E := «lemma:rightangleNC» F G E h36
      have h38 : NC F G C := «lemma:rightangleNC» F G C h30
      have h46 : TR G F E := (show NC G F E by bk)
      have h47 : TR G F C := (show NC G F C by bk)
      obtain ⟨i, j, h48⟩ := «proposition:46» G F E (by bk) (by bk)
      have h52 : OS j F G E := «lemma:oppositesideflip» j G F E (by bk)
      obtain ⟨k, l, h53⟩ := «proposition:46» G E F (by bk) (by bk)
      have h57 : OS l E G F := «lemma:oppositesideflip» l G E F (by bk)
      obtain ⟨m, n, h58⟩ := «proposition:46» F E G h5 (by bk)
      have h62 : OS n E F G := «lemma:oppositesideflip» n F E G (by bk)
      obtain ⟨o, p, h63⟩ := «proposition:47» G F E i j k l m n h46 h36 (by bk) h52 (by bk) h57 (by bk) h62
      have h70 : EF F o p n G F i j := «axiom:EFsymmetric» G F i j F o p n (by bk)
      have h71 : EF o E m p G E k l := «axiom:EFsymmetric» G E k l o E m p (by bk)
      have h72 : RE F E m n := «lemma:squarerectangle» F E m n (by bk)
      have h73 : (RR n F E) ∧ (RR F E m) ∧ (RR E m n) ∧ (RR m n F) ∧ (CR F m E n) := h72
      obtain ⟨B, h75⟩ := (show CR F m E n by bk)
      have h79 : NC F E m := «lemma:rightangleNC» F E m (by bk)
      have h80 : EF F E m n F E m n := «lemma:EFreflexive» F B m E n (by bk) (by bk) h79
      have h81 : TW G F i j G E k l F E m n := ⟨F, E, m, n, o, p, (show PG F E m n by bk), (show BE F o E by bk), (show BE n p m by bk), (show PG F o p n by bk), (show PG o E m p by bk), h70, h71, h80⟩
      obtain ⟨q, r, h82⟩ := «proposition:46» G F C (by bk) (by bk)
      have h86 : OS r F G C := «lemma:oppositesideflip» r G F C (by bk)
      obtain ⟨s, t, h87⟩ := «proposition:46» G C F (by bk) (by bk)
      have h91 : OS t C G F := «lemma:oppositesideflip» t G C F (by bk)
      obtain ⟨u, v, h92⟩ := «proposition:46» F C G (by bk) (by bk)
      have h96 : OS v C F G := «lemma:oppositesideflip» v F C G (by bk)
      obtain ⟨w, x, h97⟩ := «proposition:47» G F C q r s t u v h47 h30 (by bk) h86 (by bk) h91 (by bk) h96
      have h104 : EF F w x v G F q r := «axiom:EFsymmetric» G F q r F w x v (by bk)
      have h105 : EF w C u x G C s t := «axiom:EFsymmetric» G C s t w C u x (by bk)
      have h106 : RE F C u v := «lemma:squarerectangle» F C u v (by bk)
      have h107 : (RR v F C) ∧ (RR F C u) ∧ (RR C u v) ∧ (RR u v F) ∧ (CR F u C v) := h106
      obtain ⟨D, h109⟩ := (show CR F u C v by bk)
      have h113 : NC F C u := «lemma:rightangleNC» F C u (by bk)
      have h114 : EF F C u v F C u v := «lemma:EFreflexive» F D u C v (by bk) (by bk) h113
      have h115 : TW G F q r G C s t F C u v := ⟨F, C, u, v, w, x, (show PG F C u v by bk), (show BE F w C by bk), (show BE v x u by bk), (show PG F w x v by bk), (show PG w C u x by bk), h104, h105, h114⟩
      have h119 : TW a b c d G E k l G C s t := «proposition:II.5» A G C E a b c d G E k l G C s t h1 (by bk) h3 h6 h7 h8 (by bk) (by bk) (by bk) (by bk)
      have h120 : TW G E k l G F i j F E m n := «lemma:TWcommutative» G F i j G E k l F E m n h81
      have h121 : TW G C s t G F q r F C u v := «lemma:TWcommutative» G F q r G C s t F C u v h115
      have h123 : EF G F q r G F i j := «lemma:squaresequal» G F G F q r i j (by bk) (by bk) (by bk)
      have h124 : RE G C s t := «lemma:squarerectangle» G C s t (by bk)
      have h125 : (RR t G C) ∧ (RR G C s) ∧ (RR C s t) ∧ (RR s t G) ∧ (CR G s C t) := h124
      obtain ⟨H, h127⟩ := (show CR G s C t by bk)
      have h131 : NC G C s := «lemma:rightangleNC» G C s (by bk)
      have h132 : EF G C s t G C s t := «lemma:EFreflexive» G H s C t (by bk) (by bk) h131
      have h133 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h6
      obtain ⟨I, h135⟩ := (show CR a c b d by bk)
      have h139 : NC a b c := «lemma:rightangleNC» a b c (by bk)
      have h140 : EF a b c d a b c d := «lemma:EFreflexive» a I c b d (by bk) (by bk) h139
      have h141 : TW G C s t G F i j F C u v := «lemma:TWsubstitution» G C s t G F q r F C u v G C s t G F i j F C u v h121 h132 h123 h114
      obtain ⟨U, V, W, X, h142⟩ := «lemma:TWassociative» a b c d G E k l G C s t G F i j F C u v h119 h141
      have h145 : EF U V W X F E m n := «lemma:TWunique» G E k l G F i j U V W X F E m n (by bk) h120
      have h146 : TW a b c d F E m n F C u v := «lemma:TWsubstitution» a b c d U V W X F C u v a b c d F E m n F C u v (by bk) h140 h145 h114
      have h148 : EF F E m n e f g h := «lemma:squaresequal» F E e f m n g h (by bk) (by bk) h9
      have h150 : EF F C u v P Q R S := «lemma:squaresequal» F C P Q u v R S (by bk) (by bk) h11
      have h151 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» a b c d F E m n F C u v a b c d e f g h P Q R S h146 h140 h148 h150
      exact (show ¬(TW a b c d e f g h P Q R S) by bk) h151
    exact Classical.byContradiction hf
  exact h153

end Euclid
