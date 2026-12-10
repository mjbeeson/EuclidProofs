import EuclidLean.Basic
import EuclidLean.L_8_2
import EuclidLean.L_EFreflexive
import EuclidLean.L_NCdistinct
import EuclidLean.L_NCorder
import EuclidLean.L_TWassociative
import EuclidLean.L_TWcommutative
import EuclidLean.L_TWsubstitution
import EuclidLean.L_TWunique
import EuclidLean.L_betweennotequal
import EuclidLean.L_collinearorder
import EuclidLean.L_collinearright
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_oppositesideflip
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.L_squaresequal
import EuclidLean.Prop46
import EuclidLean.Prop47
import EuclidLean.PropII_5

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
        have h15 : EE A G G C := («lemma:congruenceflip» G A G C h2).2.1
        have h16 : EE e f G E := by subst h14; exact h10
        have h17 : EE P Q G C := by subst h14; exact h12
        have h18 : TW a b c d e f g h P Q R S := «proposition:II.5» A G C E a b c d e f g h P Q R S h1 h15 h3 h6 h7 h8 h9 h16 h11 h17
        have h19 : ¬(TW a b c d e f g h P Q R S) := h13
        exact h19 h18
      have h21 : NE F G := h20
      have h22 : NE G F := «lemma:inequalitysymmetric» F G h21
      have h23 : EE A G C G := («lemma:congruenceflip» G A G C h2).1
      have h24 : EE A F C F := («lemma:congruenceflip» F A F C h4).1
      have h25 : RR A G F := ⟨C, h1, h23, h24, h22⟩
      have h26 : CO A G C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      have h27 : NE G C := («lemma:betweennotequal» A G C h1).1
      have h28 : NE C G := «lemma:inequalitysymmetric» G C h27
      have h29 : RR C G F := «lemma:collinearright» A G F C h25 h26 h28
      have h30 : RR F G C := «lemma:8.2» C G F h29
      have h31 : CO G E C := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      have h32 : CO C G E := («lemma:collinearorder» G E C h31).2.2.1
      have h33 : NE G E := («lemma:betweennotequal» G E C h3).2.1
      have h34 : NE E G := «lemma:inequalitysymmetric» G E h33
      have h35 : RR E G F := «lemma:collinearright» C G F E h29 h32 h34
      have h36 : RR F G E := «lemma:8.2» E G F h35
      have h37 : NC F G E := «lemma:rightangleNC» F G E h36
      have h38 : NC F G C := «lemma:rightangleNC» F G C h30
      have h39 : NC G F E := («lemma:NCorder» F G E h37).1
      have h40 : NC G E F := («lemma:NCorder» F G E h37).2.1
      have h41 : NC F E G := («lemma:NCorder» G F E h39).2.1
      have h42 : NC G F C := («lemma:NCorder» F G C h38).1
      have h43 : NC G C F := («lemma:NCorder» F G C h38).2.1
      have h44 : NC F C G := («lemma:NCorder» G F C h42).2.1
      have h45 : NE F C := («lemma:NCdistinct» F C G h44).1
      have h46 : TR G F E := h39
      have h47 : TR G F C := h42
      obtain ⟨i, j, h48⟩ := «proposition:46» G F E h22 h39
      have h49 : SQ G F i j := h48.1
      have h50 : PG G F i j := h48.2.2
      have h51 : OS j G F E := h48.2.1
      have h52 : OS j F G E := «lemma:oppositesideflip» j G F E h51
      obtain ⟨k, l, h53⟩ := «proposition:46» G E F h33 h40
      have h54 : SQ G E k l := h53.1
      have h55 : PG G E k l := h53.2.2
      have h56 : OS l G E F := h53.2.1
      have h57 : OS l E G F := «lemma:oppositesideflip» l G E F h56
      obtain ⟨m, n, h58⟩ := «proposition:46» F E G h5 h41
      have h59 : SQ F E m n := h58.1
      have h60 : PG F E m n := h58.2.2
      have h61 : OS n F E G := h58.2.1
      have h62 : OS n E F G := «lemma:oppositesideflip» n F E G h61
      obtain ⟨o, p, h63⟩ := «proposition:47» G F E i j k l m n h46 h36 h49 h52 h54 h57 h59 h62
      have h64 : PG F o p n := h63.1
      have h65 : BE F o E := h63.2.1
      have h66 : PG o E m p := h63.2.2.1
      have h67 : BE n p m := h63.2.2.2.1
      have h68 : EF G F i j F o p n := h63.2.2.2.2.1
      have h69 : EF G E k l o E m p := h63.2.2.2.2.2
      have h70 : EF F o p n G F i j := «axiom:EFsymmetric» G F i j F o p n h68
      have h71 : EF o E m p G E k l := «axiom:EFsymmetric» G E k l o E m p h69
      have h72 : RE F E m n := «lemma:squarerectangle» F E m n h59
      have h73 : (RR n F E) ∧ (RR F E m) ∧ (RR E m n) ∧ (RR m n F) ∧ (CR F m E n) := h72
      have h74 : CR F m E n := h73.2.2.2.2
      obtain ⟨B, h75⟩ := id h74
      have h76 : BE F B m := h75.1
      have h77 : BE E B n := h75.2
      have h78 : RR F E m := h73.2.1
      have h79 : NC F E m := «lemma:rightangleNC» F E m h78
      have h80 : EF F E m n F E m n := «lemma:EFreflexive» F B m E n h76 h77 h79
      have h81 : TW G F i j G E k l F E m n := ⟨F, E, m, n, o, p, h60, h65, h67, h64, h66, h70, h71, h80⟩
      obtain ⟨q, r, h82⟩ := «proposition:46» G F C h22 h42
      have h83 : SQ G F q r := h82.1
      have h84 : PG G F q r := h82.2.2
      have h85 : OS r G F C := h82.2.1
      have h86 : OS r F G C := «lemma:oppositesideflip» r G F C h85
      obtain ⟨s, t, h87⟩ := «proposition:46» G C F h27 h43
      have h88 : SQ G C s t := h87.1
      have h89 : PG G C s t := h87.2.2
      have h90 : OS t G C F := h87.2.1
      have h91 : OS t C G F := «lemma:oppositesideflip» t G C F h90
      obtain ⟨u, v, h92⟩ := «proposition:46» F C G h45 h44
      have h93 : SQ F C u v := h92.1
      have h94 : PG F C u v := h92.2.2
      have h95 : OS v F C G := h92.2.1
      have h96 : OS v C F G := «lemma:oppositesideflip» v F C G h95
      obtain ⟨w, x, h97⟩ := «proposition:47» G F C q r s t u v h47 h30 h83 h86 h88 h91 h93 h96
      have h98 : PG F w x v := h97.1
      have h99 : BE F w C := h97.2.1
      have h100 : PG w C u x := h97.2.2.1
      have h101 : BE v x u := h97.2.2.2.1
      have h102 : EF G F q r F w x v := h97.2.2.2.2.1
      have h103 : EF G C s t w C u x := h97.2.2.2.2.2
      have h104 : EF F w x v G F q r := «axiom:EFsymmetric» G F q r F w x v h102
      have h105 : EF w C u x G C s t := «axiom:EFsymmetric» G C s t w C u x h103
      have h106 : RE F C u v := «lemma:squarerectangle» F C u v h93
      have h107 : (RR v F C) ∧ (RR F C u) ∧ (RR C u v) ∧ (RR u v F) ∧ (CR F u C v) := h106
      have h108 : CR F u C v := h107.2.2.2.2
      obtain ⟨D, h109⟩ := id h108
      have h110 : BE F D u := h109.1
      have h111 : BE C D v := h109.2
      have h112 : RR F C u := h107.2.1
      have h113 : NC F C u := «lemma:rightangleNC» F C u h112
      have h114 : EF F C u v F C u v := «lemma:EFreflexive» F D u C v h110 h111 h113
      have h115 : TW G F q r G C s t F C u v := ⟨F, C, u, v, w, x, h94, h99, h101, h98, h100, h104, h105, h114⟩
      have h116 : EE G E G E := «cn:congruencereflexive» G E
      have h117 : EE G C G C := «cn:congruencereflexive» G C
      have h118 : EE A G G C := («lemma:congruenceflip» G A G C h2).2.1
      have h119 : TW a b c d G E k l G C s t := «proposition:II.5» A G C E a b c d G E k l G C s t h1 h118 h3 h6 h7 h8 h54 h116 h88 h117
      have h120 : TW G E k l G F i j F E m n := «lemma:TWcommutative» G F i j G E k l F E m n h81
      have h121 : TW G C s t G F q r F C u v := «lemma:TWcommutative» G F q r G C s t F C u v h115
      have h122 : EE G F G F := «cn:congruencereflexive» G F
      have h123 : EF G F q r G F i j := «lemma:squaresequal» G F G F q r i j h122 h83 h49
      have h124 : RE G C s t := «lemma:squarerectangle» G C s t h88
      have h125 : (RR t G C) ∧ (RR G C s) ∧ (RR C s t) ∧ (RR s t G) ∧ (CR G s C t) := h124
      have h126 : CR G s C t := h125.2.2.2.2
      obtain ⟨H, h127⟩ := id h126
      have h128 : BE G H s := h127.1
      have h129 : BE C H t := h127.2
      have h130 : RR G C s := h125.2.1
      have h131 : NC G C s := «lemma:rightangleNC» G C s h130
      have h132 : EF G C s t G C s t := «lemma:EFreflexive» G H s C t h128 h129 h131
      have h133 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h6
      have h134 : CR a c b d := h133.2.2.2.2
      obtain ⟨I, h135⟩ := id h134
      have h136 : BE a I c := h135.1
      have h137 : BE b I d := h135.2
      have h138 : RR a b c := h133.2.1
      have h139 : NC a b c := «lemma:rightangleNC» a b c h138
      have h140 : EF a b c d a b c d := «lemma:EFreflexive» a I c b d h136 h137 h139
      have h141 : TW G C s t G F i j F C u v := «lemma:TWsubstitution» G C s t G F q r F C u v G C s t G F i j F C u v h121 h132 h123 h114
      obtain ⟨U, V, W, X, h142⟩ := «lemma:TWassociative» a b c d G E k l G C s t G F i j F C u v h119 h141
      have h143 : TW G E k l G F i j U V W X := h142.1
      have h144 : TW a b c d U V W X F C u v := h142.2
      have h145 : EF U V W X F E m n := «lemma:TWunique» G E k l G F i j U V W X F E m n h143 h120
      have h146 : TW a b c d F E m n F C u v := «lemma:TWsubstitution» a b c d U V W X F C u v a b c d F E m n F C u v h144 h140 h145 h114
      have h147 : EE F E e f := «lemma:congruencesymmetric» e f F E h10
      have h148 : EF F E m n e f g h := «lemma:squaresequal» F E e f m n g h h147 h59 h9
      have h149 : EE F C P Q := «lemma:congruencesymmetric» P Q F C h12
      have h150 : EF F C u v P Q R S := «lemma:squaresequal» F C P Q u v R S h149 h93 h11
      have h151 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» a b c d F E m n F C u v a b c d e f g h P Q R S h146 h140 h148 h150
      have h152 : ¬(TW a b c d e f g h P Q R S) := h13
      exact h152 h151
    exact Classical.byContradiction hf
  exact h153

end Euclid
