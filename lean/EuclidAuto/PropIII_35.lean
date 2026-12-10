import EuclidAuto.Basic
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_III_35C
import EuclidAuto.L_TWcancel
import EuclidAuto.L_TWcommutative
import EuclidAuto.L_centernotoncircle
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_rectanglesequal
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.Prop01
import EuclidAuto.Prop46
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.35» (J F P Q A B C D E a b c d e f g h : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A E C) (h7 : BE B E D) (h8 : RE a b c d) (h9 : EE a b A E) (h10 : EE b c E C) (h11 : RE e f g h) (h12 : EE e f B E) (h13 : EE f g E D) :
    EF a b c d e f g h := by
  have h14 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h15 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h3
  have h16 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h4
  have h17 : EE F D P Q := «axiom:circle-center-radius» J F P Q D h1 h5
  have h19 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h14 (by bk)
  have h21 : EE F B F D := «lemma:congruencetransitive» F B P Q F D h15 (by bk)
  have h22 : EE F C F D := «lemma:congruencetransitive» F C P Q F D h16 (by bk)
  have h84 : EF a b c d e f g h := by
    have hf : (¬(EF a b c d e f g h)) → False := by
      intro h23
      have h44 : ¬(E = F) := by
        intro h24
        have h26 : EE E A P Q := by subst h24; exact h14
        have h27 : EE E C P Q := by subst h24; exact h16
        have h28 : EE E B P Q := by subst h24; exact h15
        have h29 : EE E D P Q := by subst h24; exact h17
        have h30 : EE A E E A := «cn:equalityreverse» A E
        have h31 : EE a b E A := «lemma:congruencetransitive» a b A E E A h9 h30
        have h32 : EE a b P Q := «lemma:congruencetransitive» a b E A P Q h31 h26
        have h33 : EE B E E B := «cn:equalityreverse» B E
        have h34 : EE e f E B := «lemma:congruencetransitive» e f B E E B h12 h33
        have h35 : EE e f P Q := «lemma:congruencetransitive» e f E B P Q h34 h28
        have h37 : EE a b e f := «lemma:congruencetransitive» a b P Q e f h32 (by bk)
        have h38 : EE b c P Q := «lemma:congruencetransitive» b c E C P Q h10 h27
        have h39 : EE f g P Q := «lemma:congruencetransitive» f g E D P Q h13 h29
        have h41 : EE b c f g := «lemma:congruencetransitive» b c P Q f g h38 (by bk)
        have h42 : EF a b c d e f g h := «lemma:rectanglesequal» a b c d e f g h h8 h11 h37 h41
        exact (show ¬(EF a b c d e f g h) by bk) h42
      have h45 : NE E F := h44
      obtain ⟨x, h47⟩ := «proposition:01» F E (by bk)
      have h49 : NC F E x := (show TR F E x by bk)
      obtain ⟨i, j, h50⟩ := «proposition:46» F E x (by bk) h49
      have h52 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h4
      obtain ⟨y, h53⟩ := «proposition:01» F C h52
      have h55 : NC F C y := (show TR F C y by bk)
      obtain ⟨k, l, h56⟩ := «proposition:46» F C y h52 h55
      have h60 : TW a b c d F E i j F C k l := «lemma:III.35C» A E C F a b c d F E i j F C k l h6 h19 (by bk) h8 h9 h10 (by bk) (by bk) (by bk) (by bk)
      have h61 : TW e f g h F E i j F C k l := «lemma:III.35C» B E D F e f g h F E i j F C k l h7 h21 (by bk) h11 h12 h13 (by bk) (by bk) (by bk) h22
      have h62 : TW F E i j a b c d F C k l := «lemma:TWcommutative» a b c d F E i j F C k l h60
      have h63 : TW F E i j e f g h F C k l := «lemma:TWcommutative» e f g h F E i j F C k l h61
      have h64 : RE F E i j := «lemma:squarerectangle» F E i j (by bk)
      have h65 : (RR j F E) ∧ (RR F E i) ∧ (RR E i j) ∧ (RR i j F) ∧ (CR F i E j) := h64
      obtain ⟨G, h67⟩ := (show CR F i E j by bk)
      have h71 : NC F E i := «lemma:rightangleNC» F E i (by bk)
      have h72 : EF F E i j F E i j := «lemma:EFreflexive» F G i E j (by bk) (by bk) h71
      have h73 : RE F C k l := «lemma:squarerectangle» F C k l (by bk)
      have h74 : (RR l F C) ∧ (RR F C k) ∧ (RR C k l) ∧ (RR k l F) ∧ (CR F k C l) := h73
      obtain ⟨H, h76⟩ := (show CR F k C l by bk)
      have h80 : NC F C k := «lemma:rightangleNC» F C k (by bk)
      have h81 : EF F C k l F C k l := «lemma:EFreflexive» F H k C l (by bk) (by bk) h80
      have h82 : EF a b c d e f g h := «lemma:TWcancel» F E i j a b c d F C k l F E i j e f g h F C k l h62 h63 h72 h81
      exact (show ¬(EF a b c d e f g h) by bk) h82
    exact Classical.byContradiction hf
  exact h84

end Euclid
