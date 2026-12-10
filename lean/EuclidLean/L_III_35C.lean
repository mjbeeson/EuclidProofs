import EuclidLean.Basic
import EuclidLean.L_3_6a
import EuclidLean.L_EFreflexive
import EuclidLean.L_III_35A
import EuclidLean.L_III_35B
import EuclidLean.L_TWsubstitution
import EuclidLean.L_betweennotequal
import EuclidLean.L_congruenceflip
import EuclidLean.L_congruencesymmetric
import EuclidLean.L_congruencetransitive
import EuclidLean.L_equalitysymmetric
import EuclidLean.L_rectangleparallelogram
import EuclidLean.L_rectanglerotate
import EuclidLean.L_rightangleNC
import EuclidLean.L_squarerectangle
import EuclidLean.Prop10
import EuclidLean.Prop34

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.35C» (A E C F a b c d e f g h P Q R S : 𝕄) (h1 : BE A E C) (h2 : EE F A F C) (h3 : NE F E) (h4 : RE a b c d) (h5 : EE a b A E) (h6 : EE b c E C) (h7 : SQ e f g h) (h8 : EE e f F E) (h9 : SQ P Q R S) (h10 : EE P Q F C) :
    TW a b c d e f g h P Q R S := by
  have h11 : NE A C := («lemma:betweennotequal» A E C h1).2.2
  obtain ⟨G, h12⟩ := «proposition:10» A C h11
  have h13 : BE A G C := h12.1
  have h14 : EE G A G C := h12.2
  have h21 : (BE A E G) ∨ (E = G) ∨ (BE A G E) := by
    have hf : (¬((BE A E G) ∨ (E = G) ∨ (BE A G E))) → False := by
      intro h15
      have h16 : (¬(BE A E G)) ∧ (NE E G) ∧ (¬(BE A G E)) := ⟨fun h => h15 (Or.inl h), fun h => h15 (Or.inr (Or.inl h)), fun h => h15 (Or.inr (Or.inr (h)))⟩
      have h17 : ¬(BE A E G) := h16.1
      have h18 : NE E G := h16.2.1
      have h19 : ¬(BE A G E) := h16.2.2
      have h20 : E = G := «axiom:connectivity» A E C G h1 h13 h17 h19
      exact h18 h20
    exact Classical.byContradiction hf
  have h77 : TW a b c d e f g h P Q R S := by
    rcases h21 with h23 | h68 | h73
    · have h24 : BE C G A := «axiom:betweennesssymmetry» A G C h13
      have h25 : EE G C G A := «lemma:congruencesymmetric» G A G C h14
      have h26 : BE G E A := «axiom:betweennesssymmetry» A E G h23
      have h27 : EE F C F A := «lemma:congruencesymmetric» F A F C h2
      have h28 : RE b c d a := «lemma:rectanglerotate» a b c d h4
      have h29 : EE b c C E := («lemma:congruenceflip» b c E C h6).2.2
      have h30 : PG a b c d := «lemma:rectangleparallelogram» a b c d h4
      have h31 : (EE a d b c) ∧ (EE a b d c) ∧ (EA b a d d c b) ∧ (EA a d c c b a) ∧ (TC b a d d c b) := «proposition:34» a b c d h30
      have h32 : EE a b d c := h31.2.1
      have h33 : EE d c a b := «lemma:congruencesymmetric» a b d c h32
      have h34 : EE d c A E := «lemma:congruencetransitive» d c a b A E h33 h5
      have h35 : EE c d E A := («lemma:congruenceflip» d c A E h34).1
      have h36 : EE P Q F A := «lemma:congruencetransitive» P Q F C F A h10 h27
      have h37 : TW b c d a e f g h P Q R S := «lemma:III.35A» C G A E F b c d a e f g h P Q R S h24 h25 h26 h27 h3 h28 h29 h35 h7 h8 h9 h36
      have h38 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h4
      have h39 : CR a c b d := h38.2.2.2.2
      obtain ⟨B, h40⟩ := id h39
      have h41 : BE a B c := h40.1
      have h42 : BE b B d := h40.2
      have h43 : RR a b c := h38.2.1
      have h44 : NC a b c := «lemma:rightangleNC» a b c h43
      have h45 : EF a b c d a b c d := «lemma:EFreflexive» a B c b d h41 h42 h44
      have h46 : RE e f g h := «lemma:squarerectangle» e f g h h7
      have h47 : (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) ∧ (CR e g f h) := h46
      have h48 : CR e g f h := h47.2.2.2.2
      obtain ⟨D, h49⟩ := id h48
      have h50 : BE e D g := h49.1
      have h51 : BE f D h := h49.2
      have h52 : RR e f g := h47.2.1
      have h53 : NC e f g := «lemma:rightangleNC» e f g h52
      have h54 : EF e f g h e f g h := «lemma:EFreflexive» e D g f h h50 h51 h53
      have h55 : RE P Q R S := «lemma:squarerectangle» P Q R S h9
      have h56 : (RR S P Q) ∧ (RR P Q R) ∧ (RR Q R S) ∧ (RR R S P) ∧ (CR P R Q S) := h55
      have h57 : CR P R Q S := h56.2.2.2.2
      obtain ⟨H, h58⟩ := id h57
      have h59 : BE P H R := h58.1
      have h60 : BE Q H S := h58.2
      have h61 : RR P Q R := h56.2.1
      have h62 : NC P Q R := «lemma:rightangleNC» P Q R h61
      have h63 : EF P Q R S P Q R S := «lemma:EFreflexive» P H R Q S h59 h60 h62
      have h64 : EF a b c d b c d a := («axiom:EFpermutation» a b c d a b c d h45).1
      have h65 : EF b c d a a b c d := «axiom:EFsymmetric» a b c d b c d a h64
      have h66 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» b c d a e f g h P Q R S a b c d e f g h P Q R S h37 h65 h54 h63
      exact h66
    · have h69 : G = E := «lemma:equalitysymmetric» E G h68
      have h70 : EE E A E C := by subst h68; exact h14
      have h71 : TW a b c d e f g h P Q R S := «lemma:III.35B» A E C F a b c d e f g h P Q R S h1 h70 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact h71
    · have h74 : BE G E C := «lemma:3.6a» A G E C h73 h1
      have h75 : TW a b c d e f g h P Q R S := «lemma:III.35A» A G C E F a b c d e f g h P Q R S h13 h14 h74 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact h75
  exact h77

end Euclid
