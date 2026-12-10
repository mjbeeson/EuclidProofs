import EuclidLean.Basic
import EuclidLean.L_EFreflexive
import EuclidLean.L_III_35C
import EuclidLean.L_TWcancel
import EuclidLean.L_TWcommutative
import EuclidLean.L_centernotoncircle
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_inequalitysymmetric
import EuclidLean.L_rectanglesequal
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.Prop01
import EuclidLean.Prop46

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «proposition:III.35» (J F P Q A B C D E a b c d e f g h : 𝕄) (h1 : CI J F P Q) (h2 : ON A J) (h3 : ON B J) (h4 : ON C J) (h5 : ON D J) (h6 : BE A E C) (h7 : BE B E D) (h8 : RE a b c d) (h9 : EE a b A E) (h10 : EE b c E C) (h11 : RE e f g h) (h12 : EE e f B E) (h13 : EE f g E D) :
    EF a b c d e f g h := by
  have h14 : EE F A P Q := «axiom:circle-center-radius» J F P Q A h1 h2
  have h15 : EE F B P Q := «axiom:circle-center-radius» J F P Q B h1 h3
  have h16 : EE F C P Q := «axiom:circle-center-radius» J F P Q C h1 h4
  have h17 : EE F D P Q := «axiom:circle-center-radius» J F P Q D h1 h5
  have h18 : EE P Q F C := «lemma:congruencesymmetric» F C P Q h16
  have h19 : EE F A F C := «lemma:congruencetransitive» F A P Q F C h14 h18
  have h20 : EE P Q F D := «lemma:congruencesymmetric» F D P Q h17
  have h21 : EE F B F D := «lemma:congruencetransitive» F B P Q F D h15 h20
  have h22 : EE F C F D := «lemma:congruencetransitive» F C P Q F D h16 h20
  have h84 : EF a b c d e f g h := by
    have hf : (¬(EF a b c d e f g h)) → False := by
      intro h23
      have h44 : ¬(E = F) := by
        intro h24
        have h25 : F = E := «lemma:equalitysymmetric» E F h24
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
        have h36 : EE P Q e f := «lemma:congruencesymmetric» e f P Q h35
        have h37 : EE a b e f := «lemma:congruencetransitive» a b P Q e f h32 h36
        have h38 : EE b c P Q := «lemma:congruencetransitive» b c E C P Q h10 h27
        have h39 : EE f g P Q := «lemma:congruencetransitive» f g E D P Q h13 h29
        have h40 : EE P Q f g := «lemma:congruencesymmetric» f g P Q h39
        have h41 : EE b c f g := «lemma:congruencetransitive» b c P Q f g h38 h40
        have h42 : EF a b c d e f g h := «lemma:rectanglesequal» a b c d e f g h h8 h11 h37 h41
        have h43 : ¬(EF a b c d e f g h) := h23
        exact h43 h42
      have h45 : NE E F := h44
      have h46 : NE F E := «lemma:inequalitysymmetric» E F h45
      obtain ⟨x, h47⟩ := «proposition:01» F E h46
      have h48 : TR F E x := h47.2
      have h49 : NC F E x := h48
      obtain ⟨i, j, h50⟩ := «proposition:46» F E x h46 h49
      have h51 : SQ F E i j := h50.1
      have h52 : NE F C := «lemma:centernotoncircle» J F P Q C h1 h4
      obtain ⟨y, h53⟩ := «proposition:01» F C h52
      have h54 : TR F C y := h53.2
      have h55 : NC F C y := h54
      obtain ⟨k, l, h56⟩ := «proposition:46» F C y h52 h55
      have h57 : SQ F C k l := h56.1
      have h58 : EE F E F E := «cn:congruencereflexive» F E
      have h59 : EE F C F C := «cn:congruencereflexive» F C
      have h60 : TW a b c d F E i j F C k l := «lemma:III.35C» A E C F a b c d F E i j F C k l h6 h19 h46 h8 h9 h10 h51 h58 h57 h59
      have h61 : TW e f g h F E i j F C k l := «lemma:III.35C» B E D F e f g h F E i j F C k l h7 h21 h46 h11 h12 h13 h51 h58 h57 h22
      have h62 : TW F E i j a b c d F C k l := «lemma:TWcommutative» a b c d F E i j F C k l h60
      have h63 : TW F E i j e f g h F C k l := «lemma:TWcommutative» e f g h F E i j F C k l h61
      have h64 : RE F E i j := «lemma:squarerectangle» F E i j h51
      have h65 : (RR j F E) ∧ (RR F E i) ∧ (RR E i j) ∧ (RR i j F) ∧ (CR F i E j) := h64
      have h66 : CR F i E j := h65.2.2.2.2
      obtain ⟨G, h67⟩ := id h66
      have h68 : BE F G i := h67.1
      have h69 : BE E G j := h67.2
      have h70 : RR F E i := h65.2.1
      have h71 : NC F E i := «lemma:rightangleNC» F E i h70
      have h72 : EF F E i j F E i j := «lemma:EFreflexive» F G i E j h68 h69 h71
      have h73 : RE F C k l := «lemma:squarerectangle» F C k l h57
      have h74 : (RR l F C) ∧ (RR F C k) ∧ (RR C k l) ∧ (RR k l F) ∧ (CR F k C l) := h73
      have h75 : CR F k C l := h74.2.2.2.2
      obtain ⟨H, h76⟩ := id h75
      have h77 : BE F H k := h76.1
      have h78 : BE C H l := h76.2
      have h79 : RR F C k := h74.2.1
      have h80 : NC F C k := «lemma:rightangleNC» F C k h79
      have h81 : EF F C k l F C k l := «lemma:EFreflexive» F H k C l h77 h78 h80
      have h82 : EF a b c d e f g h := «lemma:TWcancel» F E i j a b c d F C k l F E i j e f g h F C k l h62 h63 h72 h81
      have h83 : ¬(EF a b c d e f g h) := h23
      exact h83 h82
    exact Classical.byContradiction hf
  exact h84

end Euclid
