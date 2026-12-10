import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_3_6b
import EuclidLean.L_8_2
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_TWassociative
import EuclidLean.L_TWcommutative
import EuclidLean.L_TWsubstitution
import EuclidLean.L_TWunique
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesideflip
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.L_squaresequal
import EuclidLean.Prop10
import EuclidLean.Prop46
import EuclidLean.Prop47
import EuclidLean.PropII_6

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.36A» (A C D F a b c d e f g h P Q R S : 𝕄) (h1 : BE A C D) (h2 : EE F A F C) (h3 : RE a b c d) (h4 : EE a b A D) (h5 : EE b c D C) (h6 : SQ e f g h) (h7 : EE e f F C) (h8 : SQ P Q R S) (h9 : EE P Q F D) :
    TW a b c d e f g h P Q R S := by
  have h10 : NE A C := («lemma:betweennotequal» A C D h1).2.1
  obtain ⟨G, h11⟩ := «proposition:10» A C h10
  have h12 : BE A G C := h11.1
  have h13 : EE G A G C := h11.2
  have h14 : BE G C D := «lemma:3.6a» A G C D h12 h1
  have h15 : BE A G D := «lemma:3.6b» A G C D h12 h1
  have h16 : EE A G G C := («lemma:congruenceflip» G A G C h13).2.1
  have h155 : TW a b c d e f g h P Q R S := by
    have hf : (¬(TW a b c d e f g h P Q R S)) → False := by
      intro h17
      have h23 : ¬(F = G) := by
        intro h18
        have h19 : EE e f G C := by subst h18; exact h7
        have h20 : EE P Q G D := by subst h18; exact h9
        have h21 : TW a b c d e f g h P Q R S := «proposition:II.6» A G C D a b c d e f g h P Q R S h12 h16 h1 h3 h4 h5 h6 h19 h8 h20
        have h22 : ¬(TW a b c d e f g h P Q R S) := h17
        exact h22 h21
      have h24 : NE F G := h23
      have h25 : NE G F := «lemma:inequalitysymmetric» F G h24
      have h26 : EE A G C G := («lemma:congruenceflip» G A G C h13).1
      have h27 : EE A F C F := («lemma:congruenceflip» F A F C h2).1
      have h28 : RR A G F := ⟨C, h12, h26, h27, h25⟩
      have h29 : CO A G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))
      have h30 : NE G C := («lemma:betweennotequal» A G C h12).1
      have h31 : NE C G := «lemma:inequalitysymmetric» G C h30
      have h32 : RR C G F := «lemma:collinearright» A G F C h28 h29 h31
      have h33 : RR F G C := «lemma:8.2» C G F h32
      have h34 : CO A G D := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15))))
      have h35 : NE G D := («lemma:betweennotequal» A G D h15).1
      have h36 : NE D G := «lemma:inequalitysymmetric» G D h35
      have h37 : RR D G F := «lemma:collinearright» A G F D h28 h34 h36
      have h38 : RR F G D := «lemma:8.2» D G F h37
      have h39 : NC F G C := «lemma:rightangleNC» F G C h33
      have h40 : NC F G D := «lemma:rightangleNC» F G D h38
      have h41 : NC G F C := («lemma:NCorder» F G C h39).1
      have h42 : NC G C F := («lemma:NCorder» F G C h39).2.1
      have h43 : NC F C G := («lemma:NCorder» G F C h41).2.1
      have h44 : NC G F D := («lemma:NCorder» F G D h40).1
      have h45 : NC G D F := («lemma:NCorder» F G D h40).2.1
      have h46 : NC F D G := («lemma:NCorder» G F D h44).2.1
      have h47 : NE F C := («lemma:NCdistinct» F C G h43).1
      have h48 : NE F D := («lemma:NCdistinct» F D G h46).1
      have h49 : TR G F C := h41
      have h50 : TR G F D := h44
      obtain ⟨i, j, h51⟩ := «proposition:46» G F C h25 h41
      have h52 : SQ G F i j := h51.1
      have h53 : PG G F i j := h51.2.2
      have h54 : OS j G F C := h51.2.1
      have h55 : OS j F G C := «lemma:oppositesideflip» j G F C h54
      obtain ⟨k, l, h56⟩ := «proposition:46» G C F h30 h42
      have h57 : SQ G C k l := h56.1
      have h58 : PG G C k l := h56.2.2
      have h59 : OS l G C F := h56.2.1
      have h60 : OS l C G F := «lemma:oppositesideflip» l G C F h59
      obtain ⟨m, n, h61⟩ := «proposition:46» F C G h47 h43
      have h62 : SQ F C m n := h61.1
      have h63 : PG F C m n := h61.2.2
      have h64 : OS n F C G := h61.2.1
      have h65 : OS n C F G := «lemma:oppositesideflip» n F C G h64
      obtain ⟨o, p, h66⟩ := «proposition:47» G F C i j k l m n h49 h33 h52 h55 h57 h60 h62 h65
      have h67 : PG F o p n := h66.1
      have h68 : BE F o C := h66.2.1
      have h69 : PG o C m p := h66.2.2.1
      have h70 : BE n p m := h66.2.2.2.1
      have h71 : EF G F i j F o p n := h66.2.2.2.2.1
      have h72 : EF G C k l o C m p := h66.2.2.2.2.2
      have h73 : EF F o p n G F i j := «axiom:EFsymmetric» G F i j F o p n h71
      have h74 : EF o C m p G C k l := «axiom:EFsymmetric» G C k l o C m p h72
      have h75 : RE F C m n := «lemma:squarerectangle» F C m n h62
      have h76 : (RR n F C) ∧ (RR F C m) ∧ (RR C m n) ∧ (RR m n F) ∧ (CR F m C n) := h75
      have h77 : CR F m C n := h76.2.2.2.2
      obtain ⟨B, h78⟩ := id h77
      have h79 : BE F B m := h78.1
      have h80 : BE C B n := h78.2
      have h81 : RR F C m := h76.2.1
      have h82 : NC F C m := «lemma:rightangleNC» F C m h81
      have h83 : EF F C m n F C m n := «lemma:EFreflexive» F B m C n h79 h80 h82
      have h84 : TW G F i j G C k l F C m n := ⟨F, C, m, n, o, p, h63, h68, h70, h67, h69, h73, h74, h83⟩
      obtain ⟨q, r, h85⟩ := «proposition:46» G F D h25 h44
      have h86 : SQ G F q r := h85.1
      have h87 : PG G F q r := h85.2.2
      have h88 : OS r G F D := h85.2.1
      have h89 : OS r F G D := «lemma:oppositesideflip» r G F D h88
      obtain ⟨s, t, h90⟩ := «proposition:46» G D F h35 h45
      have h91 : SQ G D s t := h90.1
      have h92 : PG G D s t := h90.2.2
      have h93 : OS t G D F := h90.2.1
      have h94 : OS t D G F := «lemma:oppositesideflip» t G D F h93
      obtain ⟨u, v, h95⟩ := «proposition:46» F D G h48 h46
      have h96 : SQ F D u v := h95.1
      have h97 : PG F D u v := h95.2.2
      have h98 : OS v F D G := h95.2.1
      have h99 : OS v D F G := «lemma:oppositesideflip» v F D G h98
      obtain ⟨w, x, h100⟩ := «proposition:47» G F D q r s t u v h50 h38 h86 h89 h91 h94 h96 h99
      have h101 : PG F w x v := h100.1
      have h102 : BE F w D := h100.2.1
      have h103 : PG w D u x := h100.2.2.1
      have h104 : BE v x u := h100.2.2.2.1
      have h105 : EF G F q r F w x v := h100.2.2.2.2.1
      have h106 : EF G D s t w D u x := h100.2.2.2.2.2
      have h107 : EF F w x v G F q r := «axiom:EFsymmetric» G F q r F w x v h105
      have h108 : EF w D u x G D s t := «axiom:EFsymmetric» G D s t w D u x h106
      have h109 : RE F D u v := «lemma:squarerectangle» F D u v h96
      have h110 : (RR v F D) ∧ (RR F D u) ∧ (RR D u v) ∧ (RR u v F) ∧ (CR F u D v) := h109
      have h111 : CR F u D v := h110.2.2.2.2
      obtain ⟨H, h112⟩ := id h111
      have h113 : BE F H u := h112.1
      have h114 : BE D H v := h112.2
      have h115 : RR F D u := h110.2.1
      have h116 : NC F D u := «lemma:rightangleNC» F D u h115
      have h117 : EF F D u v F D u v := «lemma:EFreflexive» F H u D v h113 h114 h116
      have h118 : TW G F q r G D s t F D u v := ⟨F, D, u, v, w, x, h97, h102, h104, h101, h103, h107, h108, h117⟩
      have h119 : EE G C G C := «cn:congruencereflexive» G C
      have h120 : EE G D G D := «cn:congruencereflexive» G D
      have h121 : TW a b c d G C k l G D s t := «proposition:II.6» A G C D a b c d G C k l G D s t h12 h16 h1 h3 h4 h5 h57 h119 h91 h120
      have h122 : TW G C k l G F i j F C m n := «lemma:TWcommutative» G F i j G C k l F C m n h84
      have h123 : TW G D s t G F q r F D u v := «lemma:TWcommutative» G F q r G D s t F D u v h118
      have h124 : EE G F G F := «cn:congruencereflexive» G F
      have h125 : EF G F q r G F i j := «lemma:squaresequal» G F G F q r i j h124 h86 h52
      have h126 : RE G D s t := «lemma:squarerectangle» G D s t h91
      have h127 : (RR t G D) ∧ (RR G D s) ∧ (RR D s t) ∧ (RR s t G) ∧ (CR G s D t) := h126
      have h128 : CR G s D t := h127.2.2.2.2
      obtain ⟨I, h129⟩ := id h128
      have h130 : BE G I s := h129.1
      have h131 : BE D I t := h129.2
      have h132 : RR G D s := h127.2.1
      have h133 : NC G D s := «lemma:rightangleNC» G D s h132
      have h134 : EF G D s t G D s t := «lemma:EFreflexive» G I s D t h130 h131 h133
      have h135 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h3
      have h136 : CR a c b d := h135.2.2.2.2
      obtain ⟨J, h137⟩ := id h136
      have h138 : BE a J c := h137.1
      have h139 : BE b J d := h137.2
      have h140 : RR a b c := h135.2.1
      have h141 : NC a b c := «lemma:rightangleNC» a b c h140
      have h142 : EF a b c d a b c d := «lemma:EFreflexive» a J c b d h138 h139 h141
      have h143 : TW G D s t G F i j F D u v := «lemma:TWsubstitution» G D s t G F q r F D u v G D s t G F i j F D u v h123 h134 h125 h117
      obtain ⟨U, V, W, X, h144⟩ := «lemma:TWassociative» a b c d G C k l G D s t G F i j F D u v h121 h143
      have h145 : TW G C k l G F i j U V W X := h144.1
      have h146 : TW a b c d U V W X F D u v := h144.2
      have h147 : EF U V W X F C m n := «lemma:TWunique» G C k l G F i j U V W X F C m n h145 h122
      have h148 : TW a b c d F C m n F D u v := «lemma:TWsubstitution» a b c d U V W X F D u v a b c d F C m n F D u v h146 h142 h147 h117
      have h149 : EE F C e f := «lemma:congruencesymmetric» e f F C h7
      have h150 : EF F C m n e f g h := «lemma:squaresequal» F C e f m n g h h149 h62 h6
      have h151 : EE F D P Q := «lemma:congruencesymmetric» P Q F D h9
      have h152 : EF F D u v P Q R S := «lemma:squaresequal» F D P Q u v R S h151 h96 h8
      have h153 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» a b c d F C m n F D u v a b c d e f g h P Q R S h148 h142 h150 h152
      have h154 : ¬(TW a b c d e f g h P Q R S) := h17
      exact h154 h153
    exact Classical.byContradiction hf
  exact h155

end Euclid
