import EuclidAuto.Basic
import EuclidAuto.L_3_6a
import EuclidAuto.L_EFreflexive
import EuclidAuto.L_III_35A
import EuclidAuto.L_III_35B
import EuclidAuto.L_TWsubstitution
import EuclidAuto.L_congruencetransitive
import EuclidAuto.L_rectangleparallelogram
import EuclidAuto.L_rectanglerotate
import EuclidAuto.L_rightangleNC
import EuclidAuto.L_squarerectangle
import EuclidAuto.Prop10
import EuclidAuto.Prop34
import EuclidAuto.BK
set_option maxHeartbeats 0

set_option linter.unusedSectionVars false
namespace Euclid
variable {𝕄 : Type} [EuclidSig 𝕄] [Euclid 𝕄]

theorem «lemma:III.35C» (A E C F a b c d e f g h P Q R S : 𝕄) (h1 : BE A E C) (h2 : EE F A F C) (h3 : NE F E) (h4 : RE a b c d) (h5 : EE a b A E) (h6 : EE b c E C) (h7 : SQ e f g h) (h8 : EE e f F E) (h9 : SQ P Q R S) (h10 : EE P Q F C) :
    TW a b c d e f g h P Q R S := by
  obtain ⟨G, h12⟩ := «proposition:10» A C (by bk)
  have h21 : (BE A E G) ∨ (E = G) ∨ (BE A G E) := by
    have hf : (¬((BE A E G) ∨ (E = G) ∨ (BE A G E))) → False := by
      intro h15
      have h16 : (¬(BE A E G)) ∧ (NE E G) ∧ (¬(BE A G E)) := ⟨fun h => h15 (Or.inl h), fun h => h15 (Or.inr (Or.inl h)), fun h => h15 (Or.inr (Or.inr (h)))⟩
      have h20 : E = G := «axiom:connectivity» A E C G h1 (by bk) (by bk) (by bk)
      exact (show NE E G by bk) h20
    exact Classical.byContradiction hf
  have h77 : TW a b c d e f g h P Q R S := by
    rcases h21 with h23 | h68 | h73
    · have h28 : RE b c d a := «lemma:rectanglerotate» a b c d h4
      have h30 : PG a b c d := «lemma:rectangleparallelogram» a b c d h4
      have h31 : (EE a d b c) ∧ (EE a b d c) ∧ (EA b a d d c b) ∧ (EA a d c c b a) ∧ (TC b a d d c b) := «proposition:34» a b c d h30
      have h34 : EE d c A E := «lemma:congruencetransitive» d c a b A E (by bk) h5
      have h36 : EE P Q F A := «lemma:congruencetransitive» P Q F C F A h10 (by bk)
      have h37 : TW b c d a e f g h P Q R S := «lemma:III.35A» C G A E F b c d a e f g h P Q R S (by bk) (by bk) (by bk) (by bk) h3 h28 (by bk) (by bk) h7 h8 h9 h36
      have h38 : (RR d a b) ∧ (RR a b c) ∧ (RR b c d) ∧ (RR c d a) ∧ (CR a c b d) := h4
      obtain ⟨B, h40⟩ := (show CR a c b d by bk)
      have h44 : NC a b c := «lemma:rightangleNC» a b c (by bk)
      have h45 : EF a b c d a b c d := «lemma:EFreflexive» a B c b d (by bk) (by bk) h44
      have h46 : RE e f g h := «lemma:squarerectangle» e f g h h7
      have h47 : (RR h e f) ∧ (RR e f g) ∧ (RR f g h) ∧ (RR g h e) ∧ (CR e g f h) := h46
      obtain ⟨D, h49⟩ := (show CR e g f h by bk)
      have h53 : NC e f g := «lemma:rightangleNC» e f g (by bk)
      have h54 : EF e f g h e f g h := «lemma:EFreflexive» e D g f h (by bk) (by bk) h53
      have h55 : RE P Q R S := «lemma:squarerectangle» P Q R S h9
      have h56 : (RR S P Q) ∧ (RR P Q R) ∧ (RR Q R S) ∧ (RR R S P) ∧ (CR P R Q S) := h55
      obtain ⟨H, h58⟩ := (show CR P R Q S by bk)
      have h62 : NC P Q R := «lemma:rightangleNC» P Q R (by bk)
      have h63 : EF P Q R S P Q R S := «lemma:EFreflexive» P H R Q S (by bk) (by bk) h62
      have h64 : EF a b c d b c d a := («axiom:EFpermutation» a b c d a b c d h45).1
      have h65 : EF b c d a a b c d := «axiom:EFsymmetric» a b c d b c d a h64
      have h66 : TW a b c d e f g h P Q R S := «lemma:TWsubstitution» b c d a e f g h P Q R S a b c d e f g h P Q R S h37 h65 h54 h63
      exact h66
    · have h70 : EE E A E C := by have hr := (show EE G A G C by bk); subst h68; exact hr
      have h71 : TW a b c d e f g h P Q R S := «lemma:III.35B» A E C F a b c d e f g h P Q R S h1 h70 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact h71
    · have h74 : BE G E C := «lemma:3.6a» A G E C h73 h1
      have h75 : TW a b c d e f g h P Q R S := «lemma:III.35A» A G C E F a b c d e f g h P Q R S (by bk) (by bk) h74 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact h75
  exact h77

end Euclid
